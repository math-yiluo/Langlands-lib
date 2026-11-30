# The generic-fibre comparison and the Galois actions

Module `Langlands.Correspondence.Laumon.NearbyGenericFibreGalois`. It proves the third part of
`NearbyGenericFibreComparisonStatement` ([statement](NearbyGenericFibre.md)). Let `σ` preserve
`ι`, let `τ` be a lift of `σ` to `Ω_a`, let `B` be a complex on `X` and let
`B^nr = strictChartPullback Λ ι f B`. Then the pullback of the comparison at `B^nr` along
`strictChartSpecialGalois f σ hσ`, followed by `algebraicNearbyCyclesAction Λ f B σ hσ τ hτ`,
equals `nearbyCyclesAction Λ f B σ hσ` followed by the comparison
(`nearbyGenericFibreComparison_action`).

## The square of models

`algebraicNearbyGenericGalois_comp`: the automorphism of the geometric generic fibre over `Ω_a`
given by `(σ, τ)` lies over the automorphism `traitNearbyGenericGalois f σ hσ` of the geometric
generic fibre over `Ω_s`: `algebraicNearbyGenericGalois f σ hσ τ hτ ≫ g = g ≫
traitNearbyGenericGalois f σ hσ` for `g = algebraicGenericFibreMap ι f`. Both sides are maps
into a fibre product. Their first components agree because `g` is the identity on the first
factor. Their second components agree because `τ` lifts `σ` (`hτ`).

So the morphisms of models `algebraicTraitNearbyModelGalois f σ hσ τ hτ` (on `M_a`),
`algebraicGenericFibreHom ι f : M_a ⟶ M_s` (twice) and `traitNearbyModelGalois f σ hσ` (on `M_s`)
form a commutative square. On total spaces, `algebraicGenericFibreHom ι f` is the identity. On
generic fibres, the square is `algebraicNearbyGenericGalois_comp`. On the bases, it is the square
`strictChartGalois f σ hσ ≫ 𝟙 = 𝟙 ≫ strictChartGalois f σ hσ`, and similarly for the special
fibre.

## The proof

The weil-conjectures square law `NearbyCyclesModel.Hom.pullbackExchange_square` relates the four
pullback exchanges of this square at `B^nr`. Its pullback comparisons are those of the squares
`p ≫ 𝟙 = 𝟙 ≫ p` for `p = strictChartSpecialGalois f σ hσ` and `p = strictChartGalois f σ hσ`.
By the weil-conjectures `pullbackSquareComparison_hom_app_id_right`, these are given by the
identifications `I : L(𝟙)^* ≅ 𝟭`, as `I ≫ Lp^*(I⁻¹)`.

`genericFibreComparison_action_aux` is the diagram chase in arbitrary categories. It has
functors `Ψs Ψa`, natural transformations for the three exchanges, the identifications `Is`, `I`
and the two pullback comparisons. From the square law and the descriptions of the comparisons,
it derives `Ls(C) ≫ aA = aS ≫ C`, where `C = Is⁻¹ ≫ Eg ≫ Ψa(I)` is the comparison and `aA`,
`aS` are the actions. The proof is a computation with naturality squares. The comparison and
the two actions are arguments with defining equations (`hC`, `hA`, `hS`), closed by `rfl` in the
application. So the definitions `nearbyGenericFibreComparison`, `algebraicNearbyCyclesAction`
and `nearbyCyclesAction` are matched by unfolding only, and the large isomorphisms in them are
not compared with differently written forms.
