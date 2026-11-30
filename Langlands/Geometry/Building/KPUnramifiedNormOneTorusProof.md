# Unramified norm-one tori and KP building data: proof of `KPUnramifiedNormOneTorusStatement`

The theorem `Langlands.Geometry.Building.kpUnramifiedNormOneTorus` proves exactly
`Langlands.Geometry.Building.KPUnramifiedNormOneTorusStatement.{u}` of
`Langlands.Geometry.Building.KPTorusRegressionStatement`, at an arbitrary universe `u`. The
statement's Markdown records the sources (Kaletha–Prasad, *Bruhat–Tits theory: a new approach*,
2023, and the corrections of 1 November 2024) and the meaning of every object. The proof adds no
premise.

Let `E ⊆ SeparableClosure F` be a quadratic extension of the nonarchimedean local field `F`
(`h2 : Module.finrank F E = 2`) with `hE : LocalGalois.Separable.ArithmeticUnramified F E`,
let `T = WeilGm.normOne (CommRingCat.of F) E`, and let `D : KPBuildingDatum T` satisfy the
one-group axioms (`hD`).

1. `T(F)^0 = T(F)`. This is
   `ParahoricBuildingData.normOne_centralizerZero_map_eq_top_of_unramified h2 hE` of
   `Langlands.Geometry.Building.KPNormOneKottwitzQuotient`, applied to `D.base`: by
   `Kottwitz.quotient` (KP Corollary 11.7.6) the index of `T(F)^0` is the cardinality of
   `(π₁(T)_I)^Γ`. On `π₁(T) = ℤ` an element of `Gal(SeparableClosure F / F)` acts by `+1` if
   it fixes `E` pointwise and by `-1` if it induces the nonidentity element of `Gal(E/F)`.
   For unramified `E/F` the absolute inertia subgroup (the kernel of restriction from
   `Gal(SeparableClosure F / F)` to the Galois group of the maximal unramified extension)
   fixes `E` pointwise, so `π₁(T)_I = ℤ`. Some absolute Galois element induces the
   nonidentity element of `Gal(E/F)` and acts by `-1`, so an invariant integer `x` satisfies
   `-x = x`, that is `2x = 0`, and `(π₁(T)_I)^Γ = 0`. The axioms of `D` are not used.
2. At every facet `x` the finite reductive quotient has `q + 1` elements. This is
   `KPBuildingDatum.card_finiteReductiveQuotientGroup_of_unramifiedNormOne h2 hE hD hT0 x` of
   `Langlands.Geometry.Building.KPUnramifiedNormOneQuotientCard`, with `hT0` the equality of
   step 1. That theorem compares the reductive quotient at `x` with the special fibre of a
   comparison model, the standard norm-one model of `𝒪_E/𝒪_F` (module
   `Langlands.BruhatTits.IntegralModels.UnramifiedNormOneModel`). This special fibre is the
   norm-one torus of the residue extension `𝔽_{q²}/𝔽_q` and has `q + 1` points. The model at
   `x` and the comparison model have the same neutral integral points `T(F)` and reductive
   quotients that are tori, so their positive subgroups agree (module
   `Langlands.BruhatTits.IntegralModels.PositivePointsComparison`) and the two finite
   quotients have the same number of elements.

## Provenance

This is an internal composition of the Library results named above. Step 1 is the corrected
KP Remark 2.5.15 in the unramified case, obtained here through KP §11.1 and the Kottwitz
homomorphism. Step 2 is the derived count recorded in the statement's Markdown, obtained here
through a comparison model: the standard norm-one model of `𝒪_E/𝒪_F`, constructed in
`Langlands.BruhatTits.IntegralModels.UnramifiedNormOneModel`, whose special fibre has
`(q² - 1)/(q - 1) = q + 1` residue-field points. The proof does not identify the facet's
neutral model with this comparison model. It uses only that the two have the same neutral
integral points `T(F)` and hence the same positive subgroup, so the finite group at `x` has the
same number of elements as the special fibre of the comparison model.
