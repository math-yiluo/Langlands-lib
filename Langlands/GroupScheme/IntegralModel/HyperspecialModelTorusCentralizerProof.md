# The centralizer of a maximal split torus of a hyperspecial model (proof)

Module `Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerProof` proves

- `Langlands.GroupScheme.IntegralModel.hyperspecialModelTorusCentralizer :
  HyperspecialModelTorusCentralizerStatement.{u}`

with no added hypothesis. The statement is defined in
`Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerStatement`, whose Markdown
explains it and gives its sources. In words: let `F` be a nonarchimedean local field, `G` a
connected reductive group over `F`, `M` a model of `G` over `𝒪[F]` with connected reductive
special fibre, and `j : S → M` a closed embedding of a split `𝒪[F]`-torus whose special fibre and
generic fibre `i = M.genericTorusMap S j` are maximal split tori. Then every point `z` of `G(F)`
centralizing `i` is `z = k · i(s)` with `k ∈ M.integralPoints` and `s ∈ S(F)`. The axioms used
are `propext`, `Classical.choice` and `Quot.sound`.

## Notation

- `L = inertiaFixedField F` is the maximal unramified extension of `F` in the Library's fixed
  separable closure, `𝒪' = fixedFieldIntegers F` its ring of integers, and
  `v = MaximalUnramified.valuation F` its valuation with values in `ℤₘ₀`.
- For a group scheme `H` over `F`, `rationalExtend F L H : H(F) → H_L(L)` is the extension of
  rational points to `L`, where `H_L = baseChanged F L H`.
- `characterValuationKernel v H_L` is the subgroup of `H_L(L)` of points at which every character
  of `H_L` over `L` takes a value of valuation `1`.
- `rationalCommonNormKernel H` is the subgroup of `H(F)` of points at which every character of
  `H` over `F` takes a value of normalized absolute value `1`.

## The route

The proof does not follow Borel's 9.5 through `X_*(T)^Γ`. It works with the integral centralizer
of `S`, passes to the maximal unramified extension, where the centralizer becomes split, and
corrects a point of the centralizer by a point of `S(F)` with the same character valuations.

1. `G` is quasi-split, so the centralizer `Z` of `i` is a torus. The centralizer of the special
   fibre of `S` is also a torus, because a connected reductive group over a finite field is
   quasi-split.
2. The smooth closed integral centralizer of `S` in `M` is a model `𝒵` of `Z` whose special fibre
   is a torus. Over `𝒪'` it contains a closed split torus whose generic fibre is all of `Z_L`.
   Hence `Z_L` is split, and a point of `Z(F)` is integral in `𝒵` as soon as every character of
   `Z_L` takes a unit value at it.
3. A point `x` of `Z(F)` satisfies `x ^ n = i(a) · w` with `n > 0`, `a ∈ S(F)` and `w` in the norm
   kernel. Since `Z_L` is split, restriction of characters from `Z_L` to `S_L` is surjective, so
   the character valuations of `x` over `L` factor through characters of `S`. A point `s₀ ∈ S(F)`
   realizing them exists because the valuation map of the split torus `S_F` is surjective.
   Because `L/F` is unramified, valuations of elements of `F` are the same over `F` and over
   `L`. So `x · i(s₀)⁻¹` has unit character values over `L` and is integral by step 2.

## Declarations

### `mem_integralPoints_of_rationalExtend_mem_characterValuationKernel`

Let `N : IntegralModel 𝒪[F] F H` be a model, `e` a closed homomorphism from the split torus on a
finite type `I` over `𝒪'` into the unramified base change `N.baseChangeUnramified.group`, and
suppose `N.baseChangeUnramified.genericSplitTorusHom e` is an isomorphism. If `y ∈ H(F)` and
`rationalExtend F L H y ∈ characterValuationKernel v H_L`, then `y ∈ N.integralPoints`.

Proof. By `mem_integralPoints_rationalExtend_iff_unramified` it suffices that the extension of
`y` is integral in the unramified base change. Transport it along the inverse of the generic
isomorphism to a point `p` of the split torus over `L`; `map_characterValuationKernel_le` keeps
`p` in the character-valuation kernel. Its coordinates are values of the coordinate characters,
so they have valuation `1`. By `MaximalUnramified.valuation_le_one_iff_mem_range` and
`exists_units_map_eq_of_valuation_eq_one`, each coordinate is a unit of `𝒪'`. Then
`genericSplitTorusValue_mem_integralPoints_iff` shows that the image of `p` is integral. The
lemma `rationalPoints.map_comp_apply` records that `rationalPoints.map` respects composition.

### `exists_rationalExtend_mul_inv_mem_characterValuationKernel`

Let `A` be a split torus over `F`, `s : A → Z` a homomorphism such that `characterRestrict` of the
base change of `s` to `L` is surjective, `x ∈ Z(F)`, `n ≠ 0`, `a ∈ A(F)` and `w ∈ Z(F)` with
`rationalExtend F L Z w ∈ characterValuationKernel v Z_L` and `x ^ n = s(a) · w`. Then some
`s₀ ∈ A(F)` has `rationalExtend F L Z (x · s(s₀)⁻¹) ∈ characterValuationKernel v Z_L`.

Proof. Let `H : X^*(Z_L) → ℤ` send `χ` to the order (`IntegerValuation.orderUnits v`) of `χ` at
the extension of `x`. The private lemma `orderUnits_eq_one_of_characterRestrict_eq_zero` shows
that `H` vanishes on the kernel of restriction to `A_L`. Indeed, if `χ` restricts to `0`, then
`χ` is trivial on the extension of `s(a)` (`rationalExtend_map`,
`rationalCharacterEval_characterRestrict`) and has order `0` at the extension of `w`, so
`n · H(χ) = 0`. The private lemma `exists_comp_eq_of_ker`, which uses
`AddMonoidHom.liftOfSurjective`, factors `H` as `H' ∘ characterRestrict` with
`H' : X^*(A_L) → ℤ`. Base change of characters `X^*(A) → X^*(A_L)` is bijective for a split
torus (`IsSplitTorus.characterLattice_baseChange_bijective`). The map
`H' ∘ rationalCharacters.baseChange` is therefore a homomorphism `X^*(A) → ℤ`, and
`rationalCharacterValuation_surjective_of_isSplitTorus` gives `s₀ ∈ A(F)` whose character
valuations are this homomorphism. For a character `χ` of `Z_L`, write its restriction to `A_L` as
the base change of a character `ψ` of `A`. Then the value of `χ` at the extension of `s(s₀)` is
the image in `L` of `ψ(s₀)` (`rationalCharacterEval_extend`). Its `v`-order is the normalized
order of `ψ(s₀)` in `F` (`MaximalUnramified.orderUnits_base_eq_fieldOrderUnits`), that is,
`H'(χ|_{A_L}) = H(χ)`. So the order of `χ` at the extension of `x · s(s₀)⁻¹` is `0`, and
`IntegerValuation.orderUnits_eq_one_iff` concludes.

### `exists_mul_inv_mem_integralPoints_of_isTorus_special`

Let `𝒵 : IntegralModel 𝒪[F] F Z` be a model of a torus `Z` whose special fibre is a torus, and
`s : A → Z` a maximal split torus. Every `x ∈ Z(F)` has some `s₀ ∈ A(F)` with
`x · s(s₀)⁻¹ ∈ 𝒵.integralPoints`.

Proof.

- `IntegralModel.exists_isIso_genericSplitTorusHom_baseChangeUnramified` gives a closed split
  torus `e` over `𝒪'` in the unramified base change of `𝒵` whose generic homomorphism is an
  isomorphism. Its inverse shows that `Z_L` is a split torus.
- `Plancherel.exists_split_mul_commonNormKernel`, applied to `Z` viewed as a commutative group
  scheme, gives `x ^ n = s(a) · w` with `n = Plancherel.splitNormExponent s`, positive by
  `Plancherel.splitNormExponent_pos`, and `w ∈ rationalCommonNormKernel Z`.
- `characterValuationKernelDescent_proof` identifies `rationalCommonNormKernel Z` with the
  preimage of the character-valuation kernel of `fixedFieldValuation F` over `UnramifiedClosure F`.
  `MaximalUnramified.valuation_isEquiv` transfers this to `v`, so the extension of `w` lies in
  `characterValuationKernel v Z_L`.
- The base change of `s` to `L` is a closed immersion from a split torus into the split torus
  `Z_L`, so restriction of characters is surjective
  (`IsSplitTorus.characterRestrict_surjective_of_mono`).
- `exists_rationalExtend_mul_inv_mem_characterValuationKernel` gives `s₀`, and
  `mem_integralPoints_of_rationalExtend_mem_characterValuationKernel`, applied to `𝒵` and `e`,
  shows that `x · s(s₀)⁻¹` is integral.

### `isQuasiSplit_of_reductive_model`

A connected reductive `G` over `F` with a model `M` over `𝒪[F]` whose special fibre is connected
reductive is quasi-split. Proof: `M.group` is reductive
(`IntegralModel.isReductive_of_reductive_localField`). `𝒪[F]` is a henselian local ring
(`BruhatTits.IntegralModels.henselianLocalRing_integer`) with finite residue field, so
`henselianFiniteResidueQuasiSplit` gives a relative Borel subgroup of `M.group`. Its generic
fibre is a Borel subgroup of the generic fibre (`IsRelativeBorelSubgroup.fieldPoint`), which is
connected reductive (`IsReductive.isConnectedReductive_algebraMap`). Quasi-splitness transfers
to `G` along `M.genericIso` (`IsQuasiSplit.of_iso`).

### `splitTorusDatum`

The `BruhatTits.IntegralModels.IntegralSplitTorusData` of `M` and `M.genericTorusMap S j` with
torus `S`, inclusion `j` and the identity as generic identification. The compatibility square
holds because `M.genericHom j` and `M.genericTorusMap S j` are the same composite.

### `isTorus_special_centralizerGroup`

For smooth `M` with connected reductive special fibre, the special fibre of
`(splitTorusDatum M S hS j).centralizerGroup` is a torus whenever the special fibre of `j` is a
maximal split torus. Proof: the integral centralizer represents `torusCentralizer j`
(`IntegralSplitTorusData.centralizer_properties`). Representation is preserved by base change to
`𝓀[F]` (`SubgroupFunctor.IsRepresentedBy.baseChange`), and `torusCentralizer_baseChange`
identifies the base-changed functor with the centralizer of the special fibre of `j`. The
special fibre of `M` is quasi-split by `finiteFieldQuasiSplit`, and
`IsQuasiSplit.isTorus_of_represents_maximalSplitTorusCentralizer` concludes.

### `hyperspecialModelTorusCentralizer`

Given the data of the statement and `z ∈ centralizerPoints i`:

1. `G` is quasi-split (`isQuasiSplit_of_reductive_model`) and `M.group` is smooth over `𝒪[F]`
   (`IntegralModel.isSmooth_of_reductive_localField`).
2. With `A = splitTorusDatum M S hS j`, the generic homomorphism `jZ` of the integral centralizer
   inclusion represents `torusCentralizer i`
   (`IntegralSplitTorusData.centralizer_generic_isRepresentedBy`) and is a closed subgroup
   (`IsClosedSubgroup.baseChange`, `IsClosedSubgroup.comp_iso`). Its source `Z` is a torus by
   `IsQuasiSplit.isTorus_of_represents_maximalSplitTorusCentralizer`.
3. `i` lands in its own centralizer (`range_le_torusCentralizer`), so
   `IsMaximalSplitTorus.exists_lift` gives a maximal split torus `s` of `Z` with `s ≫ jZ = i`.
4. By `torusCentralizer_carrier_base` and the representation, `z = jZ(x)` for some `x ∈ Z(F)`.
5. `exists_mul_inv_mem_integralPoints_of_isTorus_special`, applied to the model
   `A.centralizerModel jZ _` of `Z`, whose special fibre is a torus by
   `isTorus_special_centralizerGroup`, gives `s₀` with `x · s(s₀)⁻¹` integral there. By
   `IntegralSplitTorusData.centralizerModel_integralPoints_eq_comap`,
   `k = jZ(x · s(s₀)⁻¹) ∈ M.integralPoints`. Finally `z = k · jZ(s(s₀)) = k · i(s₀)`.

## Relation to the sources

The outline in the statement's Markdown (Getz–Hahn, Lemmas B.5.1–B.5.2, and Borel 9.5) uses the
greatest compact subgroup of the torus `Z(F)` and the isomorphism
`T_d(F)/°T_d(F) ≅ T(F)/°T(F)`. The Lean proof uses neither: compactness does not appear.
Unramifiedness enters in two places. First, `Z_L` splits over the maximal unramified extension,
through the integral model of `Z` whose special fibre is a torus. Second, the valuation `v` of `L`
restricts to the normalized valuation of `F`, with the same value group. The surjectivity in
Borel's isomorphism is replaced by surjectivity of character restriction for split tori, together
with surjectivity of the valuation map of `S_F`.
