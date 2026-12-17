# Restriction of normalized parabolic induction to the identity component

Let `H = G⁰` and let `P` be a parabolic pair of a real reductive group
of inner type. Write `M` for its zero Levi and `K` for the maximal compact
subgroup. If `σ` is a unitary Hilbert representation of `M`, then for any
complex exponent `ν`, restriction of normalized induction to `H` is
isometrically equivalent to normalized induction for `P.componentPair`.
The coefficient `P.componentCoefficient σ` is the original action on
`M ∩ H` via `componentZeroLeviInclusion`. This intersection can be larger
than the identity component of `M`.

This is a direct consequence of the compact realization of normalized
induction and `IdentityComponentLevi`. Put `K₀ = K ∩ H` and `L = K ∩ M`.
The factorization `K = K₀ L` implies that a continuous covariant function
on `K` is determined by its restriction to `K₀`. Conversely, a continuous
covariant function `f` on `K₀` extends by the rule

\[
 F(a m) = \sigma(m^{-1}) f(a) \qquad (a\in K_0,\ m\in L).
\]

The two choices in a factorization differ by an element of `K₀ ∩ L`, so
covariance there makes the formula independent of the choice. Multiplication
is a continuous surjection from a compact space to a Hausdorff space and
hence a quotient map. The formula therefore defines a continuous section.

To compare norms, integrate `‖F(a k)‖²` against Haar probability measures on
`K₀ × K`. For `k = b m`, the integral over `a` equals the squared norm of the
restriction by unitarity of `σ(m)` and right invariance on `K₀`. Integrating
over `k` first gives the full squared norm by left invariance on `K`.
`componentInductionEquiv` extends this linear isometry of continuous sections
in both directions by density of the smooth vectors.

The inducing representation restricts to its counterpart in `H` by the
identities for the half-sum, split coordinate and Levi projections. Factoring
an element of `H` into its compact and inducing factors there proves that
extension of compact sections to the group commutes with restriction.
The translation formula on continuous vectors and density give
`componentInductionEquiv_intertwines`. The continuous linear equivalence in
`restrict_normalizedInduction_isEquivalent` is the same isometry.
