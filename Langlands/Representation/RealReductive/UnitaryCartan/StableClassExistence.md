# Existence of stable class measures at regular points

Module `Langlands.Representation.RealReductive.UnitaryCartan.StableClassExistence`.

This module states, without proving it, that the data `StableClassMeasures` of the module
`Langlands.Representation.RealReductive.UnitaryCartan` exist at every regular point.

## Setting

`G = productUnitaryGroup ι n p` is the unitary subgroup `{g | g σ_p(g) = 1}` of the units of
`ι → M_n(ℂ)`, for the signature adjoint `σ_p`. Its factor `i` is the unitary group of the
hermitian form `diag(1^{r_i}, (-1)^{n - r_i})` with `r_i = min(p_i, n)`, written
`U(p_i, n - p_i)`. A point `γ` is regular (`IsRegularPoint`) when the characteristic polynomial
of every factor `γ_i` has distinct roots. Two points are stably conjugate (`IsStablyConjugate`)
when they are conjugate in the full unit group `∏_i GL_n(ℂ)`.

For a Haar measure `μG` on `G`, a point `γ` and `c : ℝ`, a term of
`StableClassMeasures ι n p μG γ c` consists of

- a natural number `size` and representatives `δ_0, …, δ_{size-1}` in `G`, each stably conjugate
  to `γ`, pairwise not conjugate in `G`, and such that every point stably conjugate to `γ` is
  conjugate in `G` to one of them;
- for each `δ_j`, orbit measures `OrbitMeasures ι n p μG δ_j c`: a left and right invariant Haar
  measure on the centralizer of `δ_j` whose density with respect to the trace form on the Lie
  algebra of the centralizer is `c` (`HasTraceDensity`), and a measure on the space of cosets of
  the centralizer compatible with `μG` and the centralizer measure.

The stable orbital integral `SO_γ(f) = ∑_j O_{δ_j}(f)` (`StableClassMeasures.stableOrbitalIntegral`)
is built from these data.

## Statement

`UnitaryRegularStableClassMeasuresStatement ι n p` says: for every Haar measure `μG` on `G`, every
`c > 0` and every regular point `γ`, the type `StableClassMeasures ι n p μG γ c` is nonempty.

The statement contains two claims about a regular point `γ`.

1. **Finiteness.** The stable class of `γ` meets only finitely many conjugacy classes of `G`.
   Work in one factor, the unitary group of a hermitian form `h` on `ℂ^n`, and let `g` be a
   regular element. Its eigenlines `L_λ` satisfy `h(L_λ, L_μ) = 0` unless `λ · conj(μ) = 1`. So
   for an eigenvalue of absolute value one, `h` restricted to `L_λ` is nondegenerate and has a sign
   `ε_λ = ±1`, and the other eigenlines pair into hyperbolic planes `L_λ ⊕ L_{conj(λ)⁻¹}`. Two
   regular elements of the unitary group with the same characteristic polynomial are conjugate
   in it exactly when their signs `ε_λ` agree, since an isometry matching the eigenlines then
   exists. Stably conjugate points have the same characteristic polynomials, so there are at
   most `2^n` conjugacy classes per factor in a stable class.
2. **Normalized measures.** For each representative `δ`, the centralizer of `δ` carries a Haar
   measure of trace density `c`. The centralizer is commutative, hence unimodular. The trace form
   `(X, Y) ↦ ∑_i Re tr(X_i Y_i)` is nondegenerate on the Lie algebra of the centralizer of a
   regular point: `tr(XY)` is real on the Lie algebra of `G`, and the Lie algebra of the centralizer
is a Cartan subalgebra whose complexification is diagonal in an eigenbasis of `δ`, where the
trace form is nondegenerate. So
   every Haar measure has a positive trace density and can be rescaled to density `c`. A
   compatible quotient measure exists because the centralizer is a closed subgroup and both
   groups are unimodular.

## Use

The statement provides the data needed to form the stable orbital integral `SO_u(f)` at every
regular point `u`. The smooth extension statement `UnitaryStableSmoothExtensionStatement` of the
module `Langlands.Representation.RealReductive.UnitaryCartan` concerns these stable orbital
integrals at the regular points of the compact Cartan subgroup (Shelstad 1983, §2.9).

## References

- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for real groups*,
  Publ. Math. Univ. Paris VII 15 (1983), §2.9.
