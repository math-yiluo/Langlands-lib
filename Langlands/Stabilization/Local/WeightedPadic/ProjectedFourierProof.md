# Fourier localization for a finite sum of descended characters

`Langlands.Stabilization.Local.WeightedPadic.projectedFourier` proves
[`ProjectedFourierStatement`](ProjectedFourier.md). Write $\chi_Y(\nu)$ for
`phase Y ν` and set $C(Y)=\sum_m d_m c_m(Y)$. The theorem gives finite
support of $Y\mapsto b(qY)C(Y)$ and the identity
$$
  \sum_X b(X)\int \chi_{-X}(\mu) W(\nu+\iota\mu)\,d\sigma(\mu)
    =\sum_Y b(qY)C(Y)\chi_Y(\nu)
$$
for every imaginary twist $\nu$. Both outer sums are finite.

This is the Fourier calculation for the nonarchimedean case of
J.-L. Waldspurger, *La formule des traces locale tordue*, §6.4 (8),
pp. 134–135, arXiv:1205.1100v2, `waldspurger-2012-formule-traces-locale-tordue`,
SHA-256 `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`.
The descent expansion and the hypotheses on the coefficients and projections
are inputs. For a fixed Levi the function $\Psi_m$ of p. 135 is
$b(qY)c_m(Y)$, with $b$ denoting the multiplier on heights in the Lean
statement. The Jacobian $d_m$ from p. 134 weights $\Psi_m$ once when the
Levi contributions are added.

## Finite support

`localized_support` considers the set $T_m$ on which both $b(qY)$ and
$d_m c_m(Y)$ are nonzero. If $d_m=0$, this set is empty. Otherwise the
injective map $Y\mapsto(qY,q'_mY)$ takes $T_m$ into the finite product
$\operatorname{supp}(b)\times S_m$. Thus every $T_m$ is finite. A nonzero
sum $C(Y)$ has at least one nonzero summand, so the support of the localized
coefficient lies in the finite union of the $T_m$.

## The integral at a single height

`combine_series` bounds $|C(Y)|$ by $\sum_m |d_m|\,|c_m(Y)|$, summable in
$Y$ by the hypotheses. Since all phases have modulus one, the finitely many
weighted series combine to give $W(\nu)=\sum_Y C(Y)\chi_Y(\nu)$ with
absolute convergence.

For fixed $X$ and $\nu$, `projected_coefficient` rewrites the summand of
$\chi_{-X}(\mu)W(\nu+\iota\mu)$ as
$$
  F_Y(\mu)=C(Y)\chi_Y(\nu)\chi_{qY-X}(\mu).
$$
This uses `phase_add`, the assumed duality of $q$ and $\iota$, and
`phase_sub_height` from `HeightCutoffProof`. In this form each term is
continuous by `phase_continuous`, even without a separate continuity
hypothesis on $\iota$. The lattice $\Gamma_L$ is countable because it is
the integer span of a finite basis. The constants $|C(Y)|$ dominate the
terms, and their sum is integrable under the probability measure $\sigma$.
Thus `MeasureTheory.hasSum_integral_of_dominated_convergence` permits
termwise integration. By `integral_phase` from `SpectralMeasureProof`,
the integral of $\chi_{qY-X}$ is one if $qY=X$ and zero otherwise.

## Summing over the cutoff

Multiply the resulting series by $b(X)$ and sum over $X$ in the finite
support of $b$. For each $Y$, only $X=qY$ can contribute. If this height
is outside the support, $b(qY)=0$ as well. The resulting series has terms
$b(qY)C(Y)\chi_Y(\nu)$. Their support lies in the finite set proved above,
so `tsum_eq_finsum` gives the required trigonometric polynomial.
