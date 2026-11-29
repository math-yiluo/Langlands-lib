import Langlands.AlgebraicGeometry.AlgebraicSpace.SeparatedAddCommGroupSheafSchemeRepresentabilityProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothPresentationDiagonal
import Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothRelationQuotientProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothStabilizerActionQuotientAssembly
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent
import Langlands.GroupScheme.Commutative.MultiplicativePartQuotient
import Langlands.GroupScheme.CommutativeCosetQuotient
import Langlands.GroupScheme.HomogeneousQuotientGroup
import Langlands.GroupScheme.IsomorphismSchemeLocalSection

/-! # Quotients of commutative field groups by smooth closed subgroups -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothRelationQuotient
open Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent

namespace Langlands.GroupScheme

open HomogeneousQuotientFromEmbedding (HomogeneousQuotient arrowSpace source target
  isEquivalenceRelation hasSmoothProjections relation_iff)

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
    (i : H ⟶ G) (hi : IsClosedSubgroup i) (hH : Smooth H.X.hom)

include hi in
private theorem isClosedImmersion_cosetRelation :
    _root_.AlgebraicGeometry.IsClosedImmersion
      (prod.lift (HomogeneousCosetRelation.source i) (HomogeneousCosetRelation.target i)).left := by
  have he : prod.lift (HomogeneousCosetRelation.source i) (HomogeneousCosetRelation.target i) =
      HomogeneousCosetRelation.inclusion i ≫ (LocalSectionBase.tensorToProd G.X G.X).hom := by
    apply prod.hom_ext <;> simp
  have : _root_.AlgebraicGeometry.IsClosedImmersion (HomogeneousCosetRelation.inclusion i).left :=
    HomogeneousCosetRelation.inclusion_isClosedImmersion i hi
  have : IsIso ((LocalSectionBase.tensorToProd G.X G.X).hom).left :=
    (Over.forget _).map_isIso (LocalSectionBase.tensorToProd G.X G.X).hom
  rw [he, Over.comp_left]
  infer_instance

variable [IsCommMonObj G.X] [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]

include hi hH

private theorem nonempty_smoothCommutativeSubgroupQuotient : Nonempty (HomogeneousQuotient i) := by
  have : _root_.AlgebraicGeometry.IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  let S := Spec (CommRingCat.of k)
  let Y := schemeYoneda S
  let R := arrowSpace i
  let heq := isEquivalenceRelation i
  let P := (quotientSheaf R (source i) (target i) heq).obj
  let a : Y.obj G.X ⟶ P := quotientMap R (source i) (target i) heq
  obtain ⟨hP, hd, hpb, hsm, hsurj, V, b, hbe, hbs, hvlft⟩ :=
    smoothRelationQuotient S G.X R (source i) (target i) heq
      (hasSmoothProjections i hH) inferInstance
  let F : FppfSheaf S := ⟨P, hP⟩
  have hF : IsAlgebraicSpace S F := ⟨hd, V, b, hbe, hbs⟩
  let X : Langlands.AlgebraicGeometry.AlgebraicSpace S := ⟨F, hF⟩
  let C : MorphismProperty Scheme.{u} := @_root_.AlgebraicGeometry.IsClosedImmersion
  have : C.IsStableUnderBaseChange := by
    change MorphismProperty.IsStableUnderBaseChange @_root_.AlgebraicGeometry.IsClosedImmersion.{u}
    infer_instance
  have : C.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
      @_root_.AlgebraicGeometry.IsClosedImmersion
  have hclosed : Langlands.AlgebraicGeometry.AlgebraicSpace.IsClosedImmersion (diag F.obj) :=
    relative_diagonal_of_smooth_presentation (X := X) C a hsm hsurj
      (HomogeneousCosetRelation.source i) (HomogeneousCosetRelation.target i) hpb
      (isClosedImmersion_cosetRelation i hi)
  obtain ⟨Q, hsep, hlft, ⟨hrep⟩⟩ := separatedAddCommGroupSheafSchemeRepresentability k F
    (CommutativeCosetQuotient.groupSheaf i).obj ⟨CommutativeCosetQuotient.groupSheafIso i⟩
    hF hclosed ⟨V, b, hbe, hbs, hvlft⟩
  let e : Y.obj Q ≅ F.obj := (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} F.obj Q) hrep
  let q : G.X ⟶ Q := Y.preimage (a ≫ e.inv)
  have hq : Y.map q = a ≫ e.inv := Y.map_preimage _
  have hqSm : IsSmooth (Y.map q) := by
    rw [hq]
    exact IsSmooth.comp_iso hsm e.symm
  have hqSu : Langlands.AlgebraicGeometry.AlgebraicSpace.IsSurjective (Y.map q) := by
    rw [hq]
    exact Langlands.AlgebraicGeometry.AlgebraicSpace.IsSurjective.comp_iso hsurj e.symm
  have hqq := IsPullback.of_id_fst (f := Y.map q)
  have : Smooth q.left := hqSm.projection (𝟙 _) (𝟙 _) q hqq
  have : Surjective q.left := hqSu.projection (𝟙 _) (𝟙 _) q hqq
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : CompactSpace Q.left := ⟨q.left.surjective.range_eq ▸ isCompact_range q.left.continuous⟩
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsNoetherian G.X.left := {}
  refine ⟨⟨Q, q, hsep, hlft, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩⟩
  intro T x y
  rw [← relation_iff i T x y, ← quotientMap_eq_iff R (source i) (target i) heq ⟨x⟩ ⟨y⟩]
  have hqApp (z : T ⟶ G.X) : e.inv.app (op T) (a.app (op T) ⟨z⟩) = ULift.up (z ≫ q) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hq (op T)) ⟨z⟩).symm
  constructor
  · intro hxy
    apply (ConcreteCategory.bijective_of_isIso (e.inv.app (op T))).1
    rw [hqApp, hqApp, hxy]
  · intro hxy
    exact congrArg ULift.down ((hqApp x).symm.trans ((congrArg (e.inv.app (op T)) hxy).trans (hqApp y)))

/-- A scheme quotient of a commutative field group by a smooth closed subgroup. -/
def smoothCommutativeSubgroupQuotient : HomogeneousQuotient i :=
  Classical.choice (nonempty_smoothCommutativeSubgroupQuotient i hi hH)

/-- A smooth closed subgroup of a finite-type commutative field group is the
actual kernel of a smooth fppf quotient onto a separated finite-type field group. -/
theorem exists_smooth_quotient_of_isCommMonObj :
    ∃ (Q : GroupScheme (Spec (CommRingCat.of k))) (q : G ⟶ Q),
      IsSeparated Q.X.hom ∧ LocallyOfFiniteType Q.X.hom ∧ QuasiCompact Q.X.hom ∧
        Smooth q.hom.hom.left ∧ RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q := by
  let D := smoothCommutativeSubgroupQuotient i hi hH
  have hn := MultiplicativePart.isNormal_of_isCommMonObj (SubgroupFunctor.range i)
  exact ⟨D.groupScheme hn, D.groupProjection hn, D.separated, D.locallyOfFiniteType,
    D.quasiCompact, D.groupProjection_smooth hn, D.groupProjection_isFppfQuotient hn⟩

end Langlands.GroupScheme
