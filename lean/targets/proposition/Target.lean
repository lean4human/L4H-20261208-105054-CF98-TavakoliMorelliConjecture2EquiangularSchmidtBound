import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators ComplexOrder MatrixOrder

abbrev TavakoliMorelliEAM.UnitKet (ι : Type) [Fintype ι] :=
  {u : ι → ℂ // ∑ i, ‖u i‖ ^ 2 = 1}

abbrev TavakoliMorelliEAM.LocalMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

abbrev TavakoliMorelliEAM.StateMatrix (d : ℕ) :=
  Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

noncomputable def TavakoliMorelliEAM.projector {ι : Type} [Fintype ι] (u : UnitKet ι) :
    Matrix ι ι ℂ :=
  Matrix.vecMulVec u.val (star u.val)

noncomputable def TavakoliMorelliEAM.coefficientMatrix {d : ℕ} (u : UnitKet (Fin d × Fin d)) :
    LocalMatrix d :=
  Matrix.of fun i j => u.val (i, j)

/-- A finite probability mixture of normalized kets of Schmidt rank at most r. -/
noncomputable def TavakoliMorelliEAM.SchmidtNumberLE {d : ℕ} (ρ : StateMatrix d) (r : ℕ) : Prop :=
  ∃ (N : ℕ) (p : Fin N → ℝ) (u : Fin N → UnitKet (Fin d × Fin d)),
    (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
    (∀ k, (coefficientMatrix (u k)).rank ≤ r) ∧
    ρ = ∑ k, (p k : ℂ) • projector (u k)

/-- The resolution of the identity and the common squared overlap in Eqs. (49) and (50). -/
noncomputable def TavakoliMorelliEAM.IsEAM {d n : ℕ} (u : Fin n → UnitKet (Fin d)) : Prop :=
  (∑ a, projector (u a)) = ((n : ℂ) / (d : ℂ)) • (1 : LocalMatrix d) ∧
  ∀ a b, a ≠ b → ‖dotProduct (star (u a).val) (u b).val‖ ^ 2 =
    ((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1))

noncomputable def TavakoliMorelliEAM.effect {d n : ℕ} (u : Fin n → UnitKet (Fin d))
    (a : Fin n) : LocalMatrix d :=
  ((d : ℂ) / (n : ℂ)) • projector (u a)

/-- The joint outcome probabilities from Born's rule, viewed as complex entries. -/
noncomputable def TavakoliMorelliEAM.probabilityTable {d n : ℕ} (ρ : StateMatrix d)
    (A B : Fin n → UnitKet (Fin d)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => (ρ * Matrix.kronecker (effect A a) (effect B b)).trace

/-- The sum of the singular values. -/
noncomputable def TavakoliMorelliEAM.traceNorm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (CFC.sqrt (P.conjTranspose * P)).trace.re

/-- Tavakoli and Morelli, arXiv:2402.09972v2, Conjecture 2, Eq. (52). -/
def wishpool_target_prop : Prop :=
  ∀ (d n r : ℕ), 1 ≤ d → d < n → 1 ≤ r → r ≤ d →
    ∀ (A B : Fin n → TavakoliMorelliEAM.UnitKet (Fin d)),
      TavakoliMorelliEAM.IsEAM A → TavakoliMorelliEAM.IsEAM B →
      ∀ (ρ : TavakoliMorelliEAM.StateMatrix d), TavakoliMorelliEAM.SchmidtNumberLE ρ r →
        TavakoliMorelliEAM.traceNorm (TavakoliMorelliEAM.probabilityTable ρ A B) ≤
          ((d : ℝ) * ((d : ℝ) - 1) + (r : ℝ) * ((n : ℝ) - (d : ℝ))) /
            ((n : ℝ) * ((n : ℝ) - 1))
