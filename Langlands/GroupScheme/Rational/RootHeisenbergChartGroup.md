# A multipliable root group as a vector bilinear coordinate group

Lean module: `Langlands.GroupScheme.Rational.RootHeisenbergChartGroup`, namespace
`Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm`.

Let `U` be the root group of a multipliable relative root `a` over a field `k`, with doubled
root group `U₂ ⊆ U` and quotient `V = U/U₂`. Let `N : HeisenbergNormalForm C` be a Heisenberg
normal form (module `RootHeisenbergNormalForm`): a section `sec : V → U` of schemes with
`sec(x) sec(y) = incl(cocycle(x, y)) sec(xy)`. Let `e` and `e'` be natural vector coordinates on
`V` and `U₂` (`IsNaturalVectorCoordinates`), in which the cocycle is bilinear
(`IsBilinearVectorPairing e e' N.cocycle`). The chart points `incl(w) · sec(x)`
(`testChartPoint`, module `RootHeisenbergChartPoints`) multiply by
`(w, x)(w', x') = (w + w' + cocycle(x, x'), x + x')` (`testChartPoint_mul`). This module shows
that the cocycle in coordinates is the bilinear form of its values on the standard basis. So
the chart points identify the points of `U` over every test scheme with the vector bilinear
coordinate group of these coefficients (module `VectorBilinearCoordinateGroup`).

This is a coordinate description of `U_a` as a central extension of the vector group `V` by
the vector group `U_{2a}`, with a bilinear cocycle in the group law; compare Borel–Tits,
*Groupes réductifs* (1965), Theorem 3.17, and Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), §2.6.8, for the central inclusion of `U_{2a}` and the vector quotient. The formulation is internal
to the Library.

## Contents

- `chartCocycle_add_left`, `chartCocycle_add_right`, `chartCocycle_smul_left`,
  `chartCocycle_smul_right`: the coordinate cocycle `chartCocycle e e' T` over a test scheme
  `T` is bilinear over `Γ(T)`, by `IsBilinearVectorPairing`.
- `chartCocycle_eq_sum`: hence `cocycle(x, y) = ∑ᵢⱼ xᵢ yⱼ cocycle(eᵢ, eⱼ)`.
- `chartCoefficients e e'`: the values `cocycle(eᵢ, eⱼ)` over `Spec k`, read in `k`;
  `chartCoeff T`: their images in `Γ(T)`.
- `chartCocycle_single`: over every test scheme the cocycle on basis vectors is the image of its
  rational value, by naturality of `e` and `e'`.
- `chartCocycle_eq_form`: the coordinate cocycle is `VectorBilinearCoordinate.form (chartCoeff T)`.
- `testChartPoint_origin`: the chart point of `(0, 0)` is `1`.
- `chartHom T`, `chartEquiv T`: the chart points `(x, w) ↦ incl(w) · sec(x)` as a homomorphism,
  and then a multiplicative equivalence, from `VectorBilinearCoordinate.Coordinates (chartCoeff T)`
  to the points `T ⟶ U.X` (`chartEquiv_apply`). Bijectivity comes from
  `testChartPoint_injective` and `exists_testChartPoint_eq`.
