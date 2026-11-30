# Integral extension of a cocharacter conjugation action

Module `Langlands.GroupScheme.IntegralModel.CocharacterConjugationAction`, namespace
`Langlands.GroupScheme.IntegralModel`. All declarations are at an arbitrary universe `u`.

Throughout, `R` is a domain with fraction field `K` (`[IsFractionRing R K]`), `b` is the
morphism `Spec.algebraMap R K : Spec K ⟶ Spec R`, `G` and `H` are group schemes over `Spec K`,
and `M : IntegralModel R K G`, `N : IntegralModel R K H` are integral models. For a scheme `T'`
over `Spec K`, `(Over.map b).obj T'` is `T'` regarded as a scheme over `Spec R`.
`multiplicative R K` is the Library's integral model `𝔾_{m,R}` of `𝔾_{m,K}`; its integral
points are the units of `R` (`multiplicativeSectionsEquiv`).

## Statements

### Generic points

- `genericIso_inv_hom_hom`, `genericIso_hom_inv_hom`: the underlying morphisms of schemes of
  the generic identification `M.genericIso` and of its inverse are inverse to each other.
- `genericPointsEquiv M T' : (T' ⟶ G.X) ≃* ((Over.map b).obj T' ⟶ M.group.X)`: the group
  isomorphism between the `T'`-points of `G` and the points of `M` over `T'` regarded as a
  scheme over `R`. `genericPointsEquiv_apply` gives it as the inverse adjunction bijection of
  `Over.mapPullbackAdj b` applied to `x ≫ M.genericIso.inv.hom.hom`.
- `genericPointsEquiv_naturality`: for `a : T ⟶ T'` over `Spec K`,
  `genericPointsEquiv M T (a ≫ x) = (Over.map b).map a ≫ genericPointsEquiv M T' x`.
- `genericPointsEquiv_comp_schemeHom`: if `f : G.X ⟶ H.X` is a morphism of schemes and
  `φ : M.group.X ⟶ N.group.X` satisfies
  `(Over.pullback b).map φ = M.genericIso.hom.hom.hom ≫ f ≫ N.genericIso.inv.hom.hom` (the
  conclusion of the extension lemmas of
  `Langlands.GroupScheme.IntegralModel.SchemeMorphismExtension`), then
  `genericPointsEquiv M T' x ≫ φ = genericPointsEquiv N T' (x ≫ f)`.
- `genericPointsEquiv_comp_hom`: the same for a morphism of models `φ : M.Hom N f` over a
  homomorphism `f : G ⟶ H`, with `φ.hom.hom.hom` and `f.hom.hom`.
- `genericPointsEquiv_product_lift`: for the product model `M.product N`, the comparison sends
  `lift x y` to `lift (genericPointsEquiv M T' x) (genericPointsEquiv N T' y)`.

### Separation by generic points

- `hom_ext_of_genericPoints`: let `Y`, `Z` be schemes over `Spec R` with `Y` flat and `Z`
  separated. Two morphisms `α β : Y ⟶ Z` over `Spec R` are equal if `x ≫ α = x ≫ β` for every
  scheme `T'` over `Spec K` and every `x : (Over.map b).obj T' ⟶ Y`.

### The extended action and its contracted subgroup

In this part `R` is moreover a Henselian discrete valuation ring with separably closed residue
field, and `χ : (Gm (Spec K)).toGrp ⟶ G` is a cocharacter. The hypotheses used below are:

- `hM : M.IsSmooth`;
- `hχ`: for every integral point `t` of `multiplicative R K` (a unit of `R`, seen in `K^×`)
  and every `g ∈ M.integralPoints`, the point `χ(t) g χ(t)⁻¹` of `G(K)` lies in
  `M.integralPoints`; written
  `rationalPoints.map χ t * g * (rationalPoints.map χ t)⁻¹ ∈ M.integralPoints`;
- `jU : U ⟶ G`, a homomorphism of `K`-groups whose underlying morphism of schemes is a closed
  immersion, with `hU : SubgroupFunctor.range jU ≤ Dynamic.unipotent χ`: every point of `U`
  lies in the subgroup functor `U_G(χ)` of points `g` for which `t ↦ χ(t) g χ(t)⁻¹` extends
  to the affine line with value `1` at `0`.

The statements are:

- `exists_cocharacterConjugationAction M χ hM hχ`: there is an action
  `a : AutomorphicAction (Gm (Spec R)).toGrp M.group` of `𝔾_{m,R}` on `M` by group
  automorphisms such that, for every scheme `T'` over `Spec K`, every
  `t : T' ⟶ (Gm (Spec K)).X` and every `g : T' ⟶ G.X`,
  `a.act (genericPointsEquiv (multiplicative R K) T' t) (genericPointsEquiv M T' g) =
  genericPointsEquiv M T' ((t ≫ χ.hom.hom) * g * (t ≫ χ.hom.hom)⁻¹)`.
  Call this property of `a` (`ha`) "`a` extends conjugation by `χ`".
- `genericPointsEquiv_mem_unipotent M χ a ha hg`: for an action `a` extending conjugation by
  `χ` (here `R` need only be a domain), every `T'`-point `g` of `Dynamic.unipotent χ` is sent by
  `genericPointsEquiv M T'` into the identity-limit subgroup functor `a.unipotent` of the
  action (the points whose orbit map extends to the affine line with value `1` at `0`).
- `exists_closureModelHom_factor_unipotentHom M χ a ha jU hU` (here `R` need only be a
  discrete valuation ring): the inclusion `closureModelHom M jU` of the schematic closure of
  `U` in `M` factors through the closed subgroup
  `AutomorphicAction.Affine.unipotentHom a : AutomorphicAction.Affine.unipotentScheme a ⟶
  M.group` representing `a.unipotent`; that is, there is a morphism `w` of the underlying
  schemes with `w ≫ (unipotentHom a).hom.hom = (closureModelHom M jU).hom.hom.hom`.
- `isUnipotent_baseChange_closureModel M χ hM hχ jU hU k y`: for every field `k` and every
  morphism `y : Spec k ⟶ Spec R`, the base change of the closure `closureModel M jU` along `y`
  is unipotent (`IsUnipotent`).
- `isUnipotent_specialFibre_closureModel M χ hM hχ jU hU`: in particular its special fibre,
  the base change along `residueBaseMap R`, is unipotent.

The cocharacter `χ` is defined over `K` only; it need not extend to a cocharacter of `M`. The
action of the third part extends only the conjugation action of `χ`.

## Mathematical origin

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem 8.5.2 (printed p. 311),
literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`, asserts that for a concave
function `f` and either sign, the closed subgroup scheme of `𝒢_{x,f}` given by the product of
the root-group models `𝒰_{a,x,f}`, `a ∈ Φ^{±,nd}`, has unipotent fibres. The source's proof
does not spell out this point. The module supplies a proof of it that does not depend on root
data: if `χ` is a cocharacter of the maximal split torus that is positive on every root of the
chosen sign, then the generic fibre of that subgroup scheme is contracted by `χ`, and the
subgroup scheme is the schematic closure of its generic fibre in `𝒢_{x,f}`; when conjugation
by `χ(O^×)` preserves `𝒢_{x,f}(O)` (hypothesis `hχ`), the statements above give unipotent
special and generic fibres.

The extension of the conjugation action uses the Library form
`exists_schemeHom_of_integralPoints` of Kaletha–Prasad, Corollary 2.10.10 (printed p. 124). In
the source, `o` is the ring of integers of a Henselian discretely valued field `k` and `O` that
of its maximal unramified extension; a morphism `X → Y` of affine `k`-schemes of finite type,
with `X` smooth, extends to a morphism from a smooth `o`-model of `X` to an `o`-model of `Y` if
and only if it maps the `O`-points of the first model into those of the second. Here `R` is
strictly Henselian, so it takes the place of both `o` and `O`. The identity-limit subgroup of an action of `𝔾_m` by
group automorphisms, and its description through the semidirect product `M ⋊ 𝔾_m` in which the
action becomes conjugation by a cocharacter, are those of Conrad–Gabber–Prasad,
*Pseudo-reductive Groups*, second edition (2015), §2.1 and Remark 2.1.11 (printed p. 59). The
unipotence of the fibres of a closed subgroup contracted by a cocharacter is the Library
theorem `Dynamic.isUnipotent_baseChange_of_range_le_unipotent`.

## Proof

`genericPointsEquiv`. It is the composite of postcomposition with
`M.genericIso.inv.hom.hom`, a monoid isomorphism because `M.genericIso` is an isomorphism of
group schemes (`MonObj.mul_comp`), and the Library's group isomorphism
`GroupScheme.baseChangePointsEquiv b M.group T'` between points of the base change of `M` and
points of `M` over `T'`. Naturality is `GroupScheme.baseChangePointsEquiv_naturality`.
`genericPointsEquiv_comp_schemeHom` is the naturality of the adjunction bijection in its
second argument (`Adjunction.homEquiv_naturality_right_symm`) together with the hypothesis on
`φ` and `genericIso_inv_hom_hom`. `genericPointsEquiv_comp_hom` applies it, the hypothesis
being the generic compatibility `φ.generic_comm` of the model morphism. The product formula
is checked on the two projections, which are the model morphisms `M.productFst N` and
`M.productSnd N`.

`hom_ext_of_genericPoints`. Apply the hypothesis to the counit
`ε : (Over.map b).obj ((Over.pullback b).obj Y) ⟶ Y` of the adjunction. Its underlying
morphism is the projection `pullback.fst Y.hom b`, which is scheme-theoretically dominant
because `Y` is flat over `R` and `R` is a domain with fraction field `K`. So `ε ≫ α = ε ≫ β`,
and the Library lemma `ext_of_isSchemeTheoreticallyDominant` (the target being separated)
gives `α = β`.

`exists_cocharacterConjugationAction`.

1. *The action morphism.* Let `c : 𝔾_{m,K} × G ⟶ G` be the conjugation morphism
   `(t, g) ↦ χ(t) g χ(t)⁻¹`. The product model `𝔾_{m,R} × M` is smooth (`product_isSmooth`,
   `multiplicative_isSmooth`), and its integral points are the pairs of integral points
   (`product_integralPoints`), on which `c` takes values in `M.integralPoints` by `hχ`. The
   lemma `exists_schemeHom_of_integralPoints` therefore extends `c` to a morphism
   `φ : 𝔾_{m,R} × M ⟶ M` over `Spec R`. By `genericPointsEquiv_product_lift` and
   `genericPointsEquiv_comp_schemeHom`, `φ` sends the pair of generic points `(t, g)` to the
   generic point `χ(t) g χ(t)⁻¹`; this is the property `ha`.
2. *The action laws.* The three laws of an action by group automorphisms (`one_left`,
   `mul_left`, `mul_right`) are equalities of morphisms out of `M`, `𝔾_m × 𝔾_m × M` and
   `𝔾_m × M × M`, which are flat over `R` (`prop_tensor_hom`), into the separated scheme `M`.
   By `hom_ext_of_genericPoints` it suffices to check them on points defined over schemes
   over `K`. Every such point has coordinates of the form `genericPointsEquiv … t` and
   `genericPointsEquiv … g` (the comparison is bijective), on which `φ` is conjugation by `χ`;
   since the comparison is a group isomorphism, the laws reduce to identities in the groups of
   `T'`-points of `G`, `χ(1) g χ(1)⁻¹ = g`,
   `χ(t₁t₂) g χ(t₁t₂)⁻¹ = χ(t₁) (χ(t₂) g χ(t₂)⁻¹) χ(t₁)⁻¹` and
   `χ(t) g₁g₂ χ(t)⁻¹ = (χ(t) g₁ χ(t)⁻¹)(χ(t) g₂ χ(t)⁻¹)`, which hold because `χ` is a
   homomorphism (`group`). The laws on arbitrary test schemes then follow by precomposition.

`genericPointsEquiv_mem_unipotent`. Let `e` be the extension of the orbit map
`t ↦ χ(t) g χ(t)⁻¹` of `g` to `T' × 𝔸¹_K`, with value `1` at `0`. The Library comparison
isomorphisms `Gm.mapTensorIso b T'` and `AffineLine.mapTensorIso b T'` have forward maps from
`T' × 𝔾_{m,K}` and `T' × 𝔸¹_K`, regarded over `R`, to `T' × 𝔾_{m,R}` and `T' × 𝔸¹_R`, in which
`T'` is regarded over `R`. They are compatible with the unit inclusion `𝔾_m ⟶ 𝔸¹`
(`Dynamic.mapTensorIso_unitInclusion`), the zero section (`Dynamic.mapTensorIso_zeroSection`)
and the coordinate (`Gm.mapTensorIso_hom_snd`). The forward map of `Gm.mapTensorIso b T'`
followed by the orbit map of `genericPointsEquiv M T' g` under `a` is the comparison of the
orbit map of `g` under `χ` (`AutomorphicAction.naturality`, `ha` and
`genericPointsEquiv_naturality`). The extension over `R` is the inverse
`(AffineLine.mapTensorIso b T').inv`, which runs from `T' × 𝔸¹_R` to `T' × 𝔸¹_K` regarded over
`R`, followed by the comparison `M.genericPointsEquiv _ e` of `e`. Its restriction along the
unit inclusion is the orbit map of `genericPointsEquiv M T' g`: after precomposition with the
isomorphism `(Gm.mapTensorIso b T').hom`, both become the comparison of the orbit map of `g`,
by the compatibility with the unit inclusion and the extension property of `e`. By the
compatibility with the zero section, its value at `0` is the comparison of the value `1` of `e`,
that is `1`.

`exists_closureModelHom_factor_unipotentHom`. Write `C` for the closure and `c` for its
inclusion into `M`. The counit `pP : (Over.map b).obj C_K ⟶ C` is scheme-theoretically
dominant (its underlying morphism is the projection of the fibre product, and `C` is flat over
`R`). The generic identification of `C` followed by `jU` is a point `y` of `U_G(χ)` over the
generic fibre `C_K` by `hU`; by `genericPointsEquiv_mem_unipotent` and the representability
`AutomorphicAction.Affine.isRepresentedBy_unipotentHom a`, the point
`genericPointsEquiv M C_K y` factors as `h ≫ unipotentHom a`. Since `genericPointsEquiv C C_K`
sends the generic identification of `C` to `pP` (`genericIso_hom_inv_hom`),
`genericPointsEquiv_comp_hom` gives `pP ≫ c = genericPointsEquiv M C_K y = h ≫ unipotentHom a`.
The inclusion `unipotentHom a` is a closed immersion
(`AutomorphicAction.Affine.isClosedSubgroup_unipotentHom`), so the Library lemma
`exists_over_factor_of_schematic_precomp` gives `w : C ⟶ unipotentScheme a` with
`w ≫ unipotentHom a = c`.

`isUnipotent_baseChange_closureModel`. Take the action `a` of
`exists_cocharacterConjugationAction` and the factorization `w` of
`exists_closureModelHom_factor_unipotentHom`. The semidirect product `M ⋊ 𝔾_{m,R}`
(`a.semidirectProduct`, with underlying scheme `M × 𝔾_{m,R}`) is smooth and affine over `R`.
The composite `c ≫ a.semidirectInl` of the closed immersion `c`
(`closureModelHom_isSchematicClosure`) with the closed immersion `a.semidirectInl`
(`a.isClosedSubgroup_semidirectInl`) is a closed subgroup of the semidirect product. Its
points lie in the dynamic subgroup of the cocharacter `a.semidirectInr`: a point `z` of `C`
maps to `(z ≫ w) ≫ unipotentHom a ≫ a.semidirectInl`, and `unipotentHom a ≫ a.semidirectInl`
is the representing inclusion `Dynamic.Affine.unipotentHom a.semidirectInr`
(`AutomorphicAction.Affine.unipotentHom_comp_semidirectInl`,
`Dynamic.Affine.isRepresentedBy_unipotentHom`). The Library theorem
`Dynamic.isUnipotent_baseChange_of_range_le_unipotent`, applied to the cocharacter
`a.semidirectInr` of the smooth affine group `M ⋊ 𝔾_{m,R}` and the closed subgroup
`c ≫ a.semidirectInl`, shows that the base change of `C` along `y` is unipotent.

`isUnipotent_specialFibre_closureModel` is the case `y = residueBaseMap R`.
