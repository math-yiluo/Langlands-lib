# Adjunction for arithmetic specialization

This module works on the henselian end trait `T` with origin `FourierEnd.zero`
over a field `k`, with structural map `b : T ⟶ Spec k` and rational closed point
`i : Spec k ⟶ T`. These satisfy `i ≫ b = 𝟙` (`endClosedPoint_base`). The
derived functors are those of `Λ`-module objects on the small pro-étale sites.

## The closed pullback identification

`traitClosedPullbackNatIso` is the natural isomorphism `Lb^* ⋙ Li^* ≅ 𝟭`. It is
the inverse of the comparison `L(i ≫ b)^* ≅ Lb^* ⋙ Li^*`
(`leftDerivedUpperStarCompOfEq` for `endClosedPoint_base`), followed by
`L(𝟙)^* ≅ 𝟭` (`leftDerivedUpperStarId`). Its component at `C` is the
isomorphism `traitClosedPullbackIso Λ C` of `TraitSpecialization`
(`traitClosedPullbackNatIso_app`), and likewise for the hom and inv components.
`traitClosedPullbackIso_inv_naturality` states that the inverses
`C ⟶ Li^* Lb^* C` are natural in `C`.

## The restriction and the specialization arrow

The restriction `traitSectionsRestriction Λ K : Rb_* K ⟶ Li^* K` is the inverse
of the identification at `Rb_* K`, followed by `Li^*` of the counit
`Lb^* Rb_* K ⟶ K` of `Lb^* ⊣ Rb_*`.

- `traitSectionsRestriction_naturality`: the restriction is natural in `K`.
  The proof uses the naturality of the inverses of the identification along
  `Rb_* g` and the naturality of the counit along `g`.
- `leftDerivedUpperStar_map_traitSpecializationMap`: when the restriction is
  invertible, `Li^*` of the specialization arrow `Lb^* Li^* K ⟶ K` is the
  identification `Li^* Lb^* Li^* K ≅ Li^* K` at `Li^* K`. The specialization
  arrow is the adjoint of the inverse of the restriction, which is
  `Lb^*(ρ⁻¹)` followed by the counit. After composing with the inverse of the
  identification at `Li^* K`, the naturality of that inverse along `ρ⁻¹`
  reduces `Li^*` of the arrow to `ρ⁻¹ ≫ ρ = 𝟙`.
- `traitSpecializationMap_naturality`: for invertible restrictions at `K` and
  `K'`, the specialization arrows commute with `g : K ⟶ K'` and
  `Lb^* Li^* g`. The adjoints of the inverses are natural because the
  restrictions are, by naturality of the adjunction bijection in both variables.

The arguments are carried out for an arbitrary adjunction `F ⊣ G` with a functor
`I` and isomorphisms `I (F X) ≅ X` whose inverses are natural, and then applied
to `Lb^* ⊣ Rb_*`, `I = Li^*` and the closed pullback identification.

The specialization arrow `Lb^* Li^* K ⟶ K` corresponds to the canonical
morphism `K' ⟶ K` in the proof of
[Fu (2014), Lemma 4.1](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2014/0021/0001/MRL-2014-0021-0001-a008.pdf),
printed p. 113. There a complex on the henselian trait is described as a triple
`(K_s̄, K_η̄, K_s̄ ⟶ K_η̄^I)`, and `K'` is given by the triple `(K_s̄, K_s̄, id)`:
it is the pullback along the structural map of the closed-fibre complex `K_s̄`
with its residue Galois action, its generic action being inflated along
`Gal(η̄/η) ⟶ Gal(s̄/s)`, and the closed component of `K' ⟶ K` is the identity.
Here likewise the first vertex `Lb^* Li^* K` is the pullback along `b` of the
closed-fibre complex `Li^* K` over `Spec k`; when `k` is not separably closed it
need not be constant. SGA 7 XIII (1.4.2)–(1.4.2.2), printed pp. 97–98, works on
the generic side instead: the equivariant specialization map `sp^* K_s ⟶ K_η` is
replaced by a degreewise split injection `φ'`, and the third vertex of the
resulting triangle is the equivariant cokernel `coker(φ')`, which represents the
cone of the specialization map. Neither source uses an adjunction for this step. The counit calculation
above is the formal derivation, in derived categories of pro-étale module
objects, of the fact that the closed pullback of the specialization arrow is the
identification.

`traitClosedPullbackNatIso`, its component lemmas,
`traitClosedPullbackIso_inv_naturality` and `traitSectionsRestriction_naturality`
are unconditional. `leftDerivedUpperStar_map_traitSpecializationMap` assumes that
the restriction `Rb_* K ⟶ Li^* K` is invertible, and
`traitSpecializationMap_naturality` assumes this at both `K` and `K'`; the module
does not prove these hypotheses.
