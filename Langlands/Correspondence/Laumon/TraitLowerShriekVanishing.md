# Derived sections of extensions by zero on the origin trait vanish

Module `Langlands.Correspondence.Laumon.TraitLowerShriekVanishing`, namespace
`Langlands.Henniart.Laumon`.

Let `k` be a field and `T` the henselian end trait with origin
`FourierEnd.zero` over `k`, with structural map `b : T ⟶ Spec k`
(`endTraitBase`), rational closed point `i` (`endClosedPoint`) and generic open
immersion `j : η ⟶ T` (`puncturedEndToTrait`). Let `A = endRing k` be the
henselian discrete valuation ring with `T = Spec A`. The coefficients are module
objects over `Λ_X = condensedRingObj Λ X` on the small pro-étale sites, for a
monoid object `Λ` in condensed abelian groups.

## Main result

- `traitLowerShriekSectionsVanishing : TraitLowerShriekSectionsVanishing k Λ`:
  for every object `G` of the derived category of `η`, the derived direct image
  `Rb_* (Dj_! G)` is zero. The statement `TraitLowerShriekSectionsVanishing` is
  defined in `Langlands.Correspondence.Laumon.TraitSectionsRestriction`. The
  vanishing theorem requires only `[MonObj Λ]`, not commutativity of `Λ`.
- For commutative `Λ` (`[IsCommMonObj Λ]`), the theorem
  `isIso_traitSectionsRestriction_of_traitLowerShriekSectionsVanishing` of
  `Langlands.Correspondence.Laumon.TraitSectionsRestriction` combines with the
  vanishing theorem: the restriction `Rb_* K ⟶ Li^* K`
  (`traitSectionsRestriction`) is an isomorphism for every complex `K` on `T`.

## A basis of `(Spec k)_proét`

- `weaklyEtale_specMap_algebraMap`: for an ind-étale `k`-algebra `S`,
  `Spec S ⟶ Spec k` is weakly étale.
- `fieldProEtObj k S`: the object `Spec S ⟶ Spec k` of `(Spec k)_proét`.
- `IsFieldContractibleBasis k V`: `V` is `fieldProEtObj k S` for an ind-étale
  `k`-algebra `S` that is w-contractible (`IsWContractibleRing S`).
- `isWeaklyContractible_of_isFieldContractibleBasis`: such objects are weakly
  contractible (`Scheme.ProEt.isWeaklyContractible_of_iso` of the
  weil-conjectures package).
- `exists_fieldContractibleBasis_cover`: every object `V` of `(Spec k)_proét`
  is covered by such objects. Cover `V` by affine opens `Spec C`. Each `C` is
  weakly étale over `k`, so
  `Algebra.WeaklyEtale.exists_isWContractibleRing_indEtale` gives a faithfully
  flat `C`-algebra `S` that is ind-étale over `k` and w-contractible. The map
  `Spec S ⟶ Spec C` is weakly étale by cancellation, since both `Spec S` and
  `Spec C` are weakly étale over `Spec k`. It is surjective by faithful
  flatness and quasi-compact because it is affine. So these maps form
  pro-étale coverings, and the transitivity of the topology combines them with
  the Zariski covering.

## The base change to the trait

- `traitBaseChange_isWeaklyContractible_and_subsingleton`: let `S` be an
  ind-étale, w-contractible `k`-algebra, and let `W` be the base change of
  `fieldProEtObj k S` along `b` (`MorphismProperty.Over.pullback`). Then `W` is
  weakly contractible in `T_proét`, and `j_! N` has no nonzero section over `W`
  for every abelian sheaf `N` on `η_proét`.

  The scheme of `W` is identified with `Spec (A ⊗[k] S)` (`pullbackSymmetry`
  followed by `pullbackSpecIso`). The residue map `ε : A ⟶ k` is a `k`-algebra
  map with kernel the maximal ideal. `A` is henselian along it, and the powers
  of the maximal ideal of the noetherian local ring `A` meet in zero. `S` is
  integral over `k` (`Langlands.RingTheory.isIntegral_of_indEtale`). Then:

  - every faithfully flat ind-étale `A ⊗[k] S`-algebra has a ring retraction, by
    `Langlands.RingTheory.exists_retraction_tensor` and the retraction property
    of the w-contractible ring `S`. Hence `W` is weakly contractible
    (`Scheme.ProEt.isWeaklyContractible_of_forall_exists_retraction`);
  - every nonempty open and closed subset of `Spec (A ⊗[k] S)` contains a prime
    lying over the maximal ideal of `A`
    (`Langlands.RingTheory.exists_comap_eq_of_isClopen`). Its image in `T` is
    the closed point, which is not in the image of `j`
    (`isCompl_endClosedPoint_puncturedEndToTrait`). The vanishing of the
    sections of `j_! N` is then
    `Langlands.AlgebraicGeometry.subsingleton_openImmersionLowerShriek_ab_of_forall_exists_retraction`.

## Acyclicity of `b_*` on a resolution

- `acyclic_map_comp_of_quasiIso`: a general fact about abelian categories.
  Let `F : A ⥤ B` and `G : B ⥤ C` be additive, and let `e : F ⋙ G ≅ H` with `H`
  additive and homology-preserving. If `f : K ⟶ L` is a quasi-isomorphism of
  cochain complexes and `H K` is acyclic, then `G (F L)` is acyclic. Indeed,
  `H f` is a quasi-isomorphism (`quasiIso_map_of_preservesHomology`), so `H L`
  is acyclic (`exactAt_iff_of_quasiIsoAt`), and `G (F L) ≅ H L` by
  `Functor.mapHomologicalComplexCompIso e`.
- `lowerStarCompSectionsIso Λ f V`: for `f : X ⟶ Y` and `V : Y_proét`, the
  sections of `f_* M` over `V` are the sections of `M` over the base change of
  `V` along `f`. Both sides are the same functor (`Iso.refl`).
- `acyclic_lowerStar_of_quasiIso`: if `i : j_! G ⟶ I` is a quasi-isomorphism of
  cochain complexes of module objects on `T`, with `j_!` applied termwise, then
  `b_* I` is acyclic. By
  `Langlands.AlgebraicGeometry.acyclic_of_forall_sectionsFunctor`, it suffices
  to show that its complex of sections over every basis object
  `fieldProEtObj k S` is acyclic. By `lowerStarCompSectionsIso`, this complex is
  the complex of sections of `I` over the base change `W`. Sections over `W`
  preserve homology (`preservesHomology_sectionsFunctor`), and the complex of
  sections of `j_! G` over `W` vanishes termwise by
  `traitBaseChange_isWeaklyContractible_and_subsingleton`. Conclude with
  `acyclic_map_comp_of_quasiIso`.

## The derived statement

- `traitLowerShriekSectionsVanishing`: lift `G` to a cochain complex `G'`
  (`DerivedCategory.Q.objPreimage`). Choose a quasi-isomorphism
  `i : j_! G' ⟶ I` to a K-injective complex
  (`Abelian.HasKInjectiveResolutions.exists_isKInjective`). Then
  `Dj_! G ≅ Q (j_! G') ≅ Q I` (`Functor.mapDerivedCategoryFactors`, and
  `Q.map i` is invertible by `DerivedCategory.isIso_Q_map_iff_quasiIso`). On a
  K-injective complex, `Rb_* (Q I) ≅ Q (b_* I)`
  (`Functor.rightDerivedFunctorObjQIso`). This is zero because `b_* I` is
  acyclic (`DerivedCategory.isZero_Q_obj_iff`, `acyclic_lowerStar_of_quasiIso`).

## Implementation note

The file turns off the option `backward.isDefEq.respectTransparency.types`.
With it on, instance search does not unify `@AlgebraicGeometry.WeaklyEtale`
with `MorphismProperty Scheme`. It then fails to find the instances that the
base change functor `MorphismProperty.Over.pullback` along `b` needs, such as
`MorphismProperty.HasPullbacksAlong`.

## Source

The vanishing expresses that the trait is henselian. On a henselian trait,
cohomology is computed at the closed point, which is the property behind the
description of complexes on the trait by triples in Fu, *A Thom–Sebastiani
theorem in characteristic p* (2014), proof of Lemma 4.1, printed
pp. 112–113. The proof here works in the pro-étale formalism of the
weil-conjectures package, with w-contractible rings and the henselian-pair
algebra of `Langlands.RingTheory.HenselianTensorLift`. Its derived argument
does not follow a particular text.

The proofs of `isWeaklyContractible_of_isFieldContractibleBasis` and
`exists_fieldContractibleBasis_cover` are adapted from the proofs of
`AlgebraicGeometry.ProEtale.isWeaklyContractible_of_isClosedLiftBasis` and
`AlgebraicGeometry.ProEtale.exists_closedLiftBasis_cover` in the
weil-conjectures package
(`WeilConjectures/SixFunctors/ProEtale/OpenClosed/ClosedPullbackLimits.lean`
at commit `a25955cde4f85f67bef3149a6efc3efe20c22132`, Apache 2.0 license,
`licenses/WeilConjectures/LICENSE`); the Lean file carries the modification
notice. Those lemmas concern the closed-lift basis objects
`v(V) ×_X Z ≅ Spec C̄` of `(Spec (A ⧸ I))_proét`. Here the basis objects are
`Spec S ⟶ Spec k` over a field, with `S` ind-étale over `k` and
w-contractible. The criteria of
`Langlands.AlgebraicGeometry.ProEtaleContractibleSections` are themselves
adapted from that package, as recorded in their module.
