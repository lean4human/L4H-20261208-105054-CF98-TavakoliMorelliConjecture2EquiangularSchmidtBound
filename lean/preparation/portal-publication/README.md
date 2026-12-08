# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tavakoli–Morelli Conjecture 2 on the Schmidt-number bound for equiangular measurements

## Original statement

    Let $P_n$ be the $n\times n$ table of joint outcome probabilities when Alice and Bob each perform an equiangular measurement on their part of $\rho$.
    
    $$
    (P_n)_{ab}=\operatorname{tr}\bigl[\rho(E^A_a\otimes E^B_b)\bigr].
    $$
    
    Show that every state of Schmidt number at most $r$ satisfies
    
    $$
    \|P_n\|_{\mathrm{tr}}\leq \frac{d(d-1)+r(n-d)}{n(n-1)}.
    $$

## Source or original work

    Armin Tavakoli and Simon Morelli, “Enhanced Schmidt number criteria based on correlation trace norms,” arXiv:2402.09972v2, 17 December 2024, §V.A, Conjecture 2, Eq. (52), p. 7. Phys. Rev. A 110, 062417 (2024), DOI 10.1103/PhysRevA.110.062417. The paper presents Eq. (52) as a conjecture refining Eq. (51) for the equal-dimension, equal-outcome-count setting.

## Definitions and assumptions

    Let $d,n,r$ be integers with $1\leq d$, $n>d$, and $1\leq r\leq d$. The two local spaces are both $\mathbb C^d$ and each measurement has $n$ outcomes. For each side $X\in\{A,B\}$ independently, take unit vectors $\psi^X_1,\dots,\psi^X_n\in\mathbb C^d$ satisfying Eqs. (49) and (50).
    
    $$
    \sum_{a=1}^n |\psi^X_a\rangle\langle\psi^X_a|=\frac nd I_d,\qquad |\langle\psi^X_a\mid\psi^X_b\rangle|^2=\frac{n-d}{d(n-1)}\quad(a\ne b).
    $$
    
    Use the effects
    
    $$
    E^X_a=\frac{d}{n}|\psi^X_a\rangle\langle\psi^X_a|.
    $$
    
    The bipartite density operator $\rho$ has Schmidt number at most $r$. Equivalently, it has a finite ensemble decomposition
    
    $$
    \rho=\sum_k p_k|u_k\rangle\langle u_k|,\qquad p_k\geq 0,\qquad \sum_k p_k=1.
    $$
    
    Each $u_k$ is a unit vector of Schmidt rank at most $r$, so its coefficient matrix in a product basis has rank at most $r$. The trace norm $\|P_n\|_{\mathrm{tr}}=\operatorname{tr}\sqrt{P_n^\dagger P_n}$ is the sum of the singular values of the probability table.
