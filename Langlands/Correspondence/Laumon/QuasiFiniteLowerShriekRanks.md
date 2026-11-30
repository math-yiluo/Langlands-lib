# Stalk ranks and Euler characteristics under quasi-finite direct image with compact support

Module `Langlands.Correspondence.Laumon.QuasiFiniteLowerShriekRanks`.

## Statement

`Langlands.Henniart.Laumon.QuasiFiniteLowerShriekRankStatement`: let `k` be a finite field, `ℓ`
a prime different from the characteristic of `k`, `X` and `Y` separated schemes of finite type
over `k`, `f : Y ⟶ X` a separated, quasi-compact, locally quasi-finite morphism locally of finite
type over `k`, and `K` a bounded constructible `ℓ`-adic complex on `Y`. Then

1. for every closed point `x` of `X` (a point with finite residue field),
   `deg x · r_x(f_!K) = Σ_{y ↦ x} deg y · r_y(K)`, the sum running over the closed points `y` of
   `Y` with `f(y) = x`; here `deg` is the degree over `k` (`Scheme.Hom.degreeOver` of the
   structure morphism) and `r_z` is the signed geometric stalk rank
   `Langlands.Henniart.Laumon.stalkRank`, `r_z(K) = Σ_i (-1)^i dim (𝓗^i K)_z̄`;
2. `χ_c(X_k̄, f_!K) = χ_c(Y_k̄, K)` (`Langlands.Henniart.Laumon.compactEulerCharacteristic`).

Here `f_!` is `boundedConstructibleLowerShriek`. The theorem
`Langlands.Henniart.Laumon.quasiFiniteLowerShriekRank` proves the statement.

## Source

Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
abéliennes*, Séminaire Bourbaki 286, §4, Lemme 1 (printed pp. 133–134), compares ordinary
cohomology for a finite morphism `f : C' → C` of proper smooth curves over an algebraically
closed field, with constructible torsion coefficients. Since `f` is finite, `R^q f_* A' = 0` for
`q > 0`, the Leray spectral sequence degenerates and `H^i(C', A') ≅ H^i(C, A)` for `A = f_*A'`,
"et à fortiori" `χ(C, A) = χ(C', A')`; "pour des raisons analogues" the local cohomology
satisfies `H^i_x(A) ≅ Σ_{x' ↦ x} H^i_{x'}(A')`. Clause 2 is the analogue of the Euler
characteristic identity for compactly supported geometric cohomology over a finite field.
Clause 1 is the corresponding geometric-fibre computation over a finite field: for finite `f`
the stalk of `f_*A'` at a geometric point is the direct sum of the stalks of `A'` at the
geometric points above it. Over a finite field `k` a closed point `x` of `X` splits over `k̄`
into `deg x` geometric points, and a closed point `y` above it into `deg y` geometric points,
each lying over one of those of `x`, and all geometric points over a closed point have stalks of
the same dimension; this gives the degree weights. The proof below uses direct image with
compact support to establish both identities for separated quasi-finite morphisms of finite
type.

## Further results of the module

* `finsum_prop_eq_finset_sum`: a `finsum` over the elements satisfying a predicate is the sum
  over any finset with exactly those members.
* `AlgebraicGeometry.Scheme.Hom.finite_finitePoints_fibre`: a quasi-compact locally quasi-finite
  morphism has finitely many points with finite residue field over each point.
* `AlgebraicGeometry.WeilSheaf.finrank_stalk_eq_zero_of_isZero`,
  `AlgebraicGeometry.WeilSheaf.finrank_stalk_congr`: geometric stalks of a zero Weil sheaf are
  zero, and isomorphic Weil sheaves have geometric stalks of equal dimension.
* `AlgebraicGeometry.WeilSheaf.degreeOver_mul_finrank_stalk_higherLowerShriek_zero`: for a Weil
  sheaf `F` on `X`, `f : X ⟶ Y` separated and quasi-finite and a closed point `y` of `Y`,
  `deg y · dim (f₀!F)_ȳ = Σ_{x ↦ y} deg x · dim F_x̄`.
* `AlgebraicGeometry.WeilSheaf.isZero_homologySheaf_derivedLowerShriek_of_ne_zero`: `Rf₀!F` is
  concentrated in degree `0` for such `f`.
* `AlgebraicGeometry.WeilComplex.degreeOver_mul_finrank_stalk_homologySheaf_derivedLowerShriek`
  and `AlgebraicGeometry.WeilComplex.degreeOver_mul_stalkEuler_derivedLowerShriek`: the same
  formula for each cohomology sheaf of `Rf₀!K` and for the alternating sum, for a Weil complex
  `K`.
* `Langlands.Henniart.Laumon.compactCohomologyDimension_lowerShriek`:
  `dim H^n_c(X_k̄, f_!K) = dim H^n_c(Y_k̄, K)` for every `n`, for any separated morphism `f` of
  finite type; `Langlands.Henniart.Laumon.compactEulerCharacteristic_lowerShriek` and
  `Langlands.Henniart.Laumon.degreeOver_mul_stalkRank_lowerShriek` are the two clauses of the
  statement.

## Proof

All quantities are computed on Weil realizations (`weilRealization`), which carry `f_!` to the
direct image with compact support `Rf₀!` of Weil complexes (`weilRealizationLowerShriekIso`).

*Euler characteristic.* For the structure morphisms `a_X`, `a_Y` over `k`,
`R(a_X)₀! ∘ Rf₀! ≅ R(a_Y)₀!` (`WeilComplex.nonempty_derivedLowerShriek_comp_iso` together with
`a_X ∘ f = a_Y`). Hence the compactly supported cohomology groups of `f_!K` and of `K` are
isomorphic in each degree and have equal dimensions; summing with signs gives the equality of
Euler characteristics.

*Stalk ranks.* For a Weil sheaf `F`,
`WeilSheaf.exists_charpolyRev_stalk_higherLowerShriek_zero` gives
`det(1 - T F_y | (f₀!F)_ȳ) = ∏_{x ↦ y} det(1 - T^{deg x / deg y} F_x | F_x̄)`. Frobenius acts
invertibly, so `det(1 - T F | V)` has degree `dim V` (`FrobeniusModule.natDegree_localPolynomial`)
and constant term `1`; comparing degrees and using that `deg y` divides `deg x`
(`Scheme.Hom.degreeOver_dvd_of_isOver`) gives the sheaf-level formula. For quasi-finite `f`,
`Rf₀!` carries Weil sheaves to complexes concentrated in degree `0`
(`WeilSheaf.isZero_homologySheaf_derivedLowerShriek_of_neg` and
`isZero_higherLowerShriek_of_quasiFinite`), so `𝓗^i(Rf₀!K) ≅ f₀!(𝓗^i K)`
(`WeilComplex.nonempty_homologySheaf_map_iso`), giving the formula for each `i`. Only finitely
many `𝓗^i K` are nonzero (`WeilComplex.exists_finset_isZero_homologySheaf`); outside them both
sides vanish (on the left because `deg y ≠ 0`), so the finite sums over `i` and over the finite
fibre (`Scheme.Hom.finite_finitePoints_fibre`) can be exchanged, which proves the formula for the
signed stalk ranks.
