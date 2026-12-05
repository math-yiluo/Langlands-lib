# The norm-one differential of the Harris CM coefficients

The module `Langlands.Shimura.PEL.HarrisTaylorCMCoefficientUnitaryDifferential` compares two
descriptions of the coefficient system `W_ℂ = ℂ ⊗_K W` of an algebraic representation
`ρ` of the rational similitude group over a number field `K ⊆ ℂ`, restricted to the norm-one
archimedean group `G¹ = HarrisUnitaryGroup n I d`.

- Relative Lie algebra cohomology of automorphic forms uses the actions of the archimedean
  stabilizer pair on `W_ℂ`: the compact action `D.coefficientKRepresentation C ρ` and the Lie
  action `D.coefficientLie ρ`. Along the actual norm-one pair inclusion
  `D.actualUnitaryPairInclusion C` they restrict to the norm-one pair.
- Invariant differential forms on the ball use the representation
  `cmHarrisUnitaryCoefficientRep D C ρ` of the norm-one matrix group, the restriction of the
  real coefficient representation `cmHarrisRealCoefficientRep D C ρ` along the unitary inclusion
  `j : G¹ → G(ℝ)`.

The module shows that the two compact actions agree and that the restricted Lie action is the
differential of `cmHarrisUnitaryCoefficientRep D C ρ`.

## Declarations

- `coefficientRepresentation_cmHarrisRealPoint`: at the real point `cmHarrisRealPoint D C y`
  with Harris matrix coordinate `y`, the coefficient representation `D.coefficientRepresentation
  ρ` of the real points equals `cmHarrisRealCoefficientRep D C ρ y`. Both are `ρ` evaluated at
  the image of the same point in the complex points over `K`
  (`AlgebraInvolution.baseChangeTowerSimilitudes_toMonoidHom_eq_towerPoints`).
- `coefficientKRepresentation_actualUnitaryPairInclusion`: for `k` in the norm-one compact
  subgroup `harrisUnitaryCompact n I d`,
  `D.coefficientKRepresentation C ρ ((D.actualUnitaryPairInclusion C).groupHom k)` equals
  `cmHarrisUnitaryCoefficientRep D C ρ k`. This is the previous statement at `y = j k`.
- `cmHarrisUnitaryCoefficientLie D C ρ` is the Lie action
  `D.coefficientLie ρ ∘ (D.actualUnitaryPairInclusion C).lieHom` of the complexified norm-one
  Lie algebra `HarrisUnitaryLieAlgebra n I` on `W_ℂ`.
- `isHarrisUnitaryDifferential_cmHarrisUnitaryCoefficientLie`: for `W` finite-dimensional over
  `K`, `cmHarrisUnitaryCoefficientLie D C ρ` is the differential of
  `cmHarrisUnitaryCoefficientRep D C ρ` in the sense of `IsHarrisUnitaryDifferential`: along
  every curve through `1` with tangent `X`, every matrix coefficient of the representation has
  derivative the matching matrix coefficient of the Lie action of `X` at `0`.

## Proof of the differential statement

`cmHarrisCoefficientCentralWeights` supplies a differential `ξ` of the real coefficient
representation. Its restriction `ξ ∘ harrisUnitaryLieInclusion n I` is a differential of the
norm-one representation (`IsHarrisDifferential.unitary`). It remains to show that this
restriction equals `cmHarrisUnitaryCoefficientLie D C ρ`.

For a real direction `Y` of the norm-one Lie model, `cmHarris_pointsExp_normOne` gives a real
Lie element `X` of the similitude group whose exponential `D.pointsExp C (t • X)` is the real
point of `j(exp(t Y))`, and whose complexification corresponds to `Y` under the complex Lie
chart. The Library's `hasDerivAt_pair_coefficientRepresentation_pointsExp` computes the
derivative at `0` of `t ↦ ℓ(ρ(D.pointsExp C (t • X)) w)` as `ℓ(D.coefficientLie ρ (1 ⊗ X) w)`.
By the first declaration, this curve is `t ↦ ℓ(cmHarrisUnitaryCoefficientRep D C ρ
(exp(t Y)) w)`. The exponential curve has tangent `Y` (`isHarrisUnitaryTangent_exp`), so the
differential property of `ξ` computes the same derivative as `ℓ(ξ(Y) w)`. Derivatives are
unique and linear functionals separate vectors, so the two Lie actions agree on real
directions. Every complex element is `Y − i Z` with `Y, Z` real
(`exists_harrisUnitaryRealDirections`), and both actions are `ℂ`-linear.

## Provenance

The Lie algebra of a real Lie group acts on a finite-dimensional continuous representation by
the derivative of the representation along one-parameter subgroups. This is the standard
passage from a representation to its differential. The module checks this for the Library's
two descriptions of the Harris coefficient system restricted to the norm-one group. The de Rham description of the
cohomology of `Γ \ G¹ / K` with these coefficients needs the representation of `G¹`. The
relative Lie algebra description needs the Lie action.
