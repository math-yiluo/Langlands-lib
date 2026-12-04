# The relative discriminant in the two-block descent scalar

`ordinaryTwoBlockOrbitalFactor F h x c` is the scalar in front of the sum
of block orbital integrals in the ordinary spherical two-block orbital
formula `OrdinarySphericalTwoBlockOrbitalDescent`. Its associated variant
`AssociatedSphericalTwoBlockOrbitalDescent` uses the same scalar. By
definition it is

`c⁻¹ · |det ordinaryRadicalMatrix h x|⁻¹ · δ_P(x)^{-1/2}`,

where `|·|` is the normalized absolute value of the `p`-adic field `F`.
`δ_P^{1/2}` is the Levi half modulus, and `c` compares the ambient
centralizer measure with the transport of the block measures.

`CyclicInductionParabolicWeightsStatement` asserts the following. Let
`p` be a prime, `F` a `p`-adic field and `m : Fin 2 → ℕ` with
`∑ i, (m i + 1) = r + 1`. Let `x` lie in the Levi of the standard
two-block shape `succBlockShape m h` of `GL_{r+1}(F)`. Suppose the
ambient Levi embedding of `x` is regular semisimple. Then for every
`c : ℝ≥0`,

`ordinaryTwoBlockOrbitalFactor F h x c = c⁻¹ · (√|D_P(x)|)⁻¹`,

with `D_P(x) = relativeParabolicDiscriminant (succBlockShape m h) F x`
and the normalized absolute value `|·|`. The half modulus therefore
cancels. The theorem `cyclicInductionParabolicWeights` proves the
statement at a single universe of `F`.

## Proof

`det_twistedUpperRadicalOperator_one_eq_ordinaryRadicalMatrix` identifies
two Jacobians for an arbitrary Levi element `x`. One is the determinant of
the upper radical operator `twistedUpperRadicalOperator` at the
identity automorphism of `F`. The other is the determinant of
`ordinaryRadicalMatrix h x`. The linear isomorphism used to compare
them sends the lower Lie algebra of the two-block shape to rectangular
coordinates. It transposes the strictly lower block and reindexes its
positions by `Fin (m 0 + 1) × Fin (m 1 + 1)`. For the upper radical
element of a rectangular matrix `X`, the identity-twisted radical fibre
of `x` is the upper radical element of `X - x₀⁻¹ X x₁`. This is the
operator of `ordinaryRadicalMatrix`, so the two determinants are equal
by `LinearMap.det_conj`.

`ordinaryTwoBlockOrbitalFactor_eq_discriminant` then applies the
Library's `inv_absolute_det_twistedUpperRadicalOperator` at the trivial
cyclic algebra. Its discriminant hypothesis holds because
`twistedRelativeParabolicDiscriminant_one` reduces the twisted relative
discriminant to `relativeParabolicDiscriminant`. That discriminant is
nonzero by `relativeParabolicDiscriminant_ne_zero`, since the embedded
element is regular semisimple. The formula gives

`|det ordinaryRadicalMatrix h x|⁻¹ = (√|D_P(x)|)⁻¹ · δ_P(x)^{1/2}`.

The Levi modulus of the instance-built local field data agrees with that of
the canonical topological data of `F`. Substituting the formula into
the definition of the factor cancels the half modulus with its inverse.

## Source

The statement is derived for the parabolic descent step of Waldspurger,
*Sur les intégrales orbitales tordues pour les groupes linéaires : un
lemme fondamental*, Canad. J. Math. 43 (1991), VIII.5, pp. 894–895.
That proof compares orbital integrals on `GL_n` and on a Levi through
the normalized discriminants `Δ_G(γ)` and `Δ_L(γ)`. The present module
writes the corresponding scalar of the Library's two-block formula in
terms of the relative discriminant.
