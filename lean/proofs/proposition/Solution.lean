-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteEAM

open scoped BigOperators ComplexOrder MatrixOrder
open TavakoliMorelliEAM
open D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteEAM
  (EAM proj Pn proj_eq_outer)

private def upstreamKet {ι : Type} [Fintype ι] (u : UnitKet ι) : Ket ι :=
  ⟨u.val, u.property⟩

private theorem upstreamProjector {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : UnitKet ι) : proj (upstreamKet u) = projector u :=
  proj_eq_outer (upstreamKet u)

private def upstreamEAM {d n : ℕ} (u : Fin n → UnitKet (Fin d))
    (hn : d < n) (hu : IsEAM u) : EAM d n :=
  ⟨fun a => upstreamKet (u a), hn, by simpa only [upstreamProjector] using hu.1, hu.2⟩

private theorem upstreamEffect {d n : ℕ} (u : Fin n → UnitKet (Fin d))
    (hn : d < n) (hu : IsEAM u) (a : Fin n) :
    (upstreamEAM u hn hu).effect a = effect u a := by
  change ((d : ℂ) / (n : ℂ)) • proj (upstreamKet (u a)) =
    ((d : ℂ) / (n : ℂ)) • projector (u a)
  rw [upstreamProjector]

private theorem upstreamSchmidt {d r : ℕ} {ρ : StateMatrix d}
    (hρ : SchmidtNumberLE ρ r) :
    D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteEAM.SchmidtNumberLE ρ r := by
  obtain ⟨N, p, u, hp, hsum, hrank, hstate⟩ := hρ
  refine ⟨N, p, fun k => upstreamKet (u k), hp, hsum, hrank, ?_⟩
  simpa only [upstreamProjector] using hstate

private theorem traceProductReal {ι : Type} [Fintype ι] (X Y : Matrix ι ι ℂ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (X * Y).trace = ((X * Y).trace.re : ℂ) := by
  have hstar : star (X * Y).trace = (X * Y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.eq,
      Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im hstar
    change (starRingEnd ℂ (X * Y).trace).im = _ at him
    rw [Complex.conj_im] at him
    simpa using (show (X * Y).trace.im = 0 by linarith)

private theorem upstreamTable {d n r : ℕ} (ρ : StateMatrix d)
    (A B : Fin n → UnitKet (Fin d)) (hn : d < n) (hA : IsEAM A) (hB : IsEAM B)
    (hρ : SchmidtNumberLE ρ r) :
    probabilityTable ρ A B = Pn ρ (upstreamEAM A hn hA) (upstreamEAM B hn hB) := by
  have hermitianProjector {ι : Type} [Fintype ι] [DecidableEq ι] (u : UnitKet ι) :
      (projector u).IsHermitian := by
    rw [← upstreamProjector]
    exact MState.Hermitian (MState.pure (upstreamKet u))
  have hermitianState : ρ.IsHermitian := by
    obtain ⟨N, p, u, _, _, _, rfl⟩ := hρ
    exact isSelfAdjoint_sum Finset.univ fun k _ =>
      (hermitianProjector (u k)).smul (by simp [isSelfAdjoint_iff])
  have hermitianEffect (u : Fin n → UnitKet (Fin d)) (a : Fin n) :
      (effect u a).IsHermitian :=
    (hermitianProjector (u a)).smul (by simp [isSelfAdjoint_iff, star_div₀])
  ext a b
  change (ρ * Matrix.kronecker (effect A a) (effect B b)).trace =
    (((ρ * Matrix.kronecker ((upstreamEAM A hn hA).effect a)
      ((upstreamEAM B hn hB).effect b)).trace).re : ℂ)
  rw [upstreamEffect, upstreamEffect]
  apply traceProductReal ρ _ hermitianState
  change (Matrix.kronecker (effect A a) (effect B b)).conjTranspose = _
  simpa only [Matrix.kronecker, (hermitianEffect A a).eq, (hermitianEffect B b).eq] using
    Matrix.conjTranspose_kronecker (effect A a) (effect B b)

theorem wishpool_solution : wishpool_target_prop := by
  intro d n r hd hn hr hrd A B hA hB ρ hρ
  rw [upstreamTable ρ A B hn hA hB hρ]
  exact D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteEAM.result
    d n r hd hr hrd (upstreamEAM A hn hA) (upstreamEAM B hn hB) ρ (upstreamSchmidt hρ)
