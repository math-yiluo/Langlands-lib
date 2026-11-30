# Solutions of the birational group law are Néron models

The module `Langlands.AbelianScheme.TranslationExtension.NeronSolution` proves that every
solution containing all of `X` of the birational group law of
`Langlands.AbelianScheme.TranslationExtension.GroupLaw` has the Néron mapping property.
It follows Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §4.4, Corollary 4,
printed pp. 110–111, whose proof uses Weil's extension theorem (§4.4, Theorem 1, printed
p. 109) (literature ID `bosch-lutkebohmert-raynaud-1990-neron-models`; printed page `p` is
PDF page `p + 7`).

Throughout, `R` is a discrete valuation ring with fraction field `K`, `B` an abelian
variety over `K`, `X` a scheme over `Spec R` with `e : B.X ≅ X_K`, `m` a
`BirationalGroupLaw X.hom` and `σ` a solution of `m`
(`Langlands.AlgebraicGeometry.BirationalGroupLaw.Solution`) with `σ.domain = ⊤`; write
`G` for the group scheme `σ.group` over `Spec R`.

## The embedding of `X` into the group

- `toDomain` and `emb`: since `σ.domain = ⊤`, the embedding of the solution gives an open
  immersion `emb : X ⟶ G` over `Spec R` (`emb_comp`, `isOpenImmersion_emb`), with the
  same image as `σ.embedding` (`range_emb`).
- `mem_range_emb_of_ne`: every point of `G` over the generic point of `Spec R` lies in the
  image of `X`. The image of the generic fibre `X_K ≅ B` in `G_K` is closed because `X_K`
  is proper over `Spec K` (`IsProper.of_comp`), and every point of `G` specializes, in its
  fibre, from a point of the image of `X` (`σ.embedding_dense`).
- `embK`: the induced open immersion `X_K ⟶ G_K`; `isIso_embK` and `isIso_embKOver` show
  that it is an isomorphism (an open immersion which is surjective by the previous item,
  `isIso_iff_isOpenImmersion_and_surjective`).

## The unit

`ContainsGenericFibre m` says that the domain of `m` contains the generic fibre of
`X ×_R X`, and `IsGenericLaw e m` that on points over `Spec K` the law `m` is the group
law of `B` transported by `e`; `Langlands.AbelianScheme.TranslationExtension.exists_birationalGroupLaw`
provides both. `emb_eq_unit`: under these hypotheses, a point `q` of `X` over `Spec K`
with `bpt e k q hq = 1` is mapped by `emb` to the unit of `G`. Indeed `m(q, q) = q`, so the
compatibility `σ.mul_eq` gives `g = g · g` for the point `g = emb ∘ q` of `G`, whence
`g = 1` (`one_left` computes the unit of the group of points).

## Topological lemmas

- `isGood_of_map`: an injective morphism over `Spec R` reflects good points (in the sense
  of `Langlands.AbelianScheme.TranslationExtension.Fibres`).
- `meets_components_of_isGood`: an open subset containing every good point meets every
  irreducible component of the closed fibre. The generic point of the closure of a
  component is a good point, by maximality of irreducible components.
- `isOpenImmersion_map_snd`: for an open immersion `j : A ⟶ G` over `S` and `t : T ⟶ S`,
  the induced morphism `T ×_S A ⟶ T ×_S G` is an open immersion; the square it forms with
  `j` is a pullback square (`IsPullback.of_right`) and open immersions are stable under
  base change.

## The Néron mapping property

`genericFibreRestrict_surjective`: assume `TranslationExtensionProperty R K B X e`,
`ContainsGenericFibre m` and `IsGenericLaw e m`. For a smooth `t : T ⟶ Spec R`, every
morphism `v : T_K ⟶ G_K` over `Spec K` is the restriction of a morphism `T ⟶ G` over
`Spec R`. The proof:

1. Let `a : T_K ⟶ B` be `v` followed by the inverse of `embK` and by `e⁻¹`. The
   translation extension property with `Z = T` gives an open `V''` of `T ×_R X` and
   `t' : V'' ⟶ X` extending `(z, x) ↦ a(z) · x`.
2. Let `J : T ×_R X ⟶ T ×_R G` be the open immersion induced by `emb` and `V` the image of
   `V''`. Every good point of `T ×_R G` lies in `V`: its second component is a good point
   of `G` (`isGood_map_of_flat`; the projection is smooth), hence lies in the image of
   `X`, so the point is `J(w)` for a good point `w` of `T ×_R X`, which lies in `V''`
   (`isGood_mem_of_components`). So `V` contains the generic fibre and meets every
   irreducible component of the closed fibre.
3. Weil's extension theorem in the form of the Library's
   `GoodReductionJacobian.RelativeGroupLaw.exists_opens_diagonal_difference_extension` and
   `GoodReductionJacobian.RelativeGroupLaw.exists_extension_of_diagonal_difference_extension`,
   applied to the group law `relativeGroupLawOfGrpObj` of `G`, extends `emb ∘ t'` on `V`
   to a morphism `φ' : T ×_R G ⟶ G`.
4. The required morphism is `φ' ∘ (id, ε ∘ t)`, where `ε` is the unit section of `G`. On
   the generic fibre, the point `(z, ε)` of `T ×_R G` is `J(z, x₀)` with `x₀` the point of
   `X` corresponding to the unit of `B` (by `emb_eq_unit` and injectivity of `emb`), and
   the generic formula of `t'` gives `t'(z, x₀) = a(z)`, whose image under `emb` is
   `v(z)`.

`neronModelPropertyBundle`: under the same hypotheses, the structure morphism of `G`
satisfies `NeronModelInfra.NeronModelPropertyBundle R K`: smoothness, separatedness, local
finite type and quasi-compactness are fields of the solution, injectivity of the
restriction to the generic fibre is
`NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated`, and surjectivity
is `genericFibreRestrict_surjective`.

`exists_birationalGroupLaw_neron`: a smooth separated `X` with the translation extension
property carries a `BirationalGroupLaw X.hom` `m` whose domain and universal translations
contain the generic fibre of `X ×_R X` and all of whose solutions with domain `⊤` have
the properties of `NeronModelPropertyBundle`; it combines
`exists_birationalGroupLaw` with `neronModelPropertyBundle`.

`neronModelOfWeakNeronModel_of_translationExtensionModel`: the proposition
`Langlands.AbelianScheme.TranslationExtensionModelStatement` implies
`Langlands.AbelianScheme.NeronModelOfWeakNeronModelStatement`. The former gives, for a
model `W` with the weak Néron mapping property, a smooth, separated, quasi-compact,
surjective model `X` locally of finite type with the translation extension property, which
is clause 1 of the latter; `exists_birationalGroupLaw_neron` gives clauses 2 and 3.
