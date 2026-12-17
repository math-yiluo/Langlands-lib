import Langlands.AlgebraicGeometry.Stacks.AtlasImages
import Langlands.AlgebraicGeometry.Stacks.ClosedImages
import Langlands.AlgebraicGeometry.ClosedRationalPoints

/-! # The proper Deligne–Mumford homeomorphism criterion -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Stacks
namespace PointGeometry

variable {k : Type u} [Field k] [IsAlgClosed k]
  {F G : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
  {U V : Over (Spec (CommRingCat.of k))}

private lemma closed_of_rational [LocallyOfFiniteType U.hom] {Z : Set U.left}
    (hZ : IsClosed Z) (h : ∀ a : (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ⟶ U, a.left (IsLocalRing.closedPoint k) ∈ Z) :
    ∀ x, x ∈ Z := by
  intro x
  by_contra hx
  obtain ⟨a, ha⟩ := ClosedRationalPoints.exists_rationalPoint_mem (X := U)
    ⟨Zᶜ, hZ.isOpen_compl⟩ ⟨x, hx⟩
  exact ha (h a)

variable (α : Pseudofunctor.StrongTrans F G)
  (he : (α.app (.mk (op (Over.mk (𝟙 (Spec (CommRingCat.of k))))))).toFunctor.IsEquivalence)

include he in
lemma surjective (hG : LocallyOfFiniteTypeStack G) (hc : IsClosedMap (pointsMap α)) :
    Function.Surjective (pointsMap α) := by
  obtain ⟨U, ξ, hξ, hf⟩ := hG
  intro p
  obtain ⟨x, rfl⟩ := presentation_surj hξ p
  let Z := pt ξ ⁻¹' Set.range (pointsMap α)
  have hZ : IsClosed Z := hc.isClosed_range.preimage (continuous_pointOf _)
  refine closed_of_rational (U := U) hZ ?_ x
  intro a
  let A := (α.app (.mk (op (Over.mk (𝟙 (Spec (CommRingCat.of k))))))).toFunctor
  let η := A.objPreimage (pull a ξ)
  let y := IsLocalRing.closedPoint k
  exact ⟨pt η y, (pointOf_iso (A.objObjPreimageIso (pull a ξ)) y).trans (pointOf_pullback a ξ y)⟩

include he in
/-- On a locally finite type test, geometric isomorphism of images is reflected
by using rational points on a chart of the target isomorphism space. -/
lemma reflect_locus [∀ A, IsGroupoid (Obj F A)] [∀ A, IsGroupoid (Obj G A)]
    (hf : IsSeparatedStack F) (hg : IsSeparatedStack G) [LocallyOfFiniteType U.hom]
    (ξ η : Obj F U) : locus (act α ξ) (act α η) ⊆ locus ξ η := by
  obtain ⟨W, a, ha, ⟨e⟩, _, hr⟩ := locus_chart hg (act α ξ) (act α η)
  have : LocallyOfFiniteType W.hom := by rw [← Over.w a]; infer_instance
  rw [hr]
  rintro _ ⟨w, rfl⟩
  refine closed_of_rational (U := W) ((locus_closed hf ξ η).preimage a.left.continuous) ?_ w
  intro b
  let i := Langlands.CategoryTheory.PseudofunctorPointFiber.pullIso e b (b ≫ a) (b ≫ a) rfl rfl
  let j := natIso α (b ≫ a) ξ ≪≫ i ≪≫ (natIso α (b ≫ a) η).symm
  exact ⟨(Over.mk (𝟙 (Spec (CommRingCat.of k)))), b ≫ a, IsLocalRing.closedPoint k, rfl,
    ⟨(α.app (.mk (op (Over.mk (𝟙 (Spec (CommRingCat.of k))))))).toFunctor.preimageIso j⟩⟩

private def comparePair (a : V ⟶ U) {W : Over (Spec (CommRingCat.of k))}
    (b : W ⟶ V) (ξ : Obj F U) :
    pull b (act α (pull a ξ)) ≅ pull (b ≫ a) (act α ξ) :=
  (G.map b.op.toLoc).toFunctor.mapIso (natIso α a ξ) ≪≫ (cmp a b (act α ξ)).symm

include he in
lemma injective [∀ A, IsGroupoid (Obj F A)] [∀ A, IsGroupoid (Obj G A)]
    (hf : IsSeparatedStack F) (hg : IsSeparatedStack G) (ht : LocallyOfFiniteTypeStack F) :
    Function.Injective (pointsMap α) := by
  obtain ⟨U, ξ, hξ, hu⟩ := ht
  intro p q h
  obtain ⟨x, rfl⟩ := presentation_surj hξ p
  obtain ⟨y, rfl⟩ := presentation_surj hξ q
  change pt (act α ξ) x = pt (act α ξ) y at h
  obtain ⟨W, a, b, w, rfl, rfl, ⟨e⟩⟩ := refine_eq h
  let V := Over.mk (pullback.fst U.hom U.hom ≫ U.hom)
  let l : V ⟶ U := Over.homMk (pullback.fst U.hom U.hom)
  let r : V ⟶ U := Over.homMk (pullback.snd U.hom U.hom) pullback.condition.symm
  have : LocallyOfFiniteType V.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst U.hom U.hom ≫ U.hom))
  let c : W ⟶ V := Over.homMk (pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm))
    (by simp [V])
  have hl : c ≫ l = a := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hr : c ≫ r = b := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have he' : pull (c ≫ l) (act α ξ) ≅ pull (c ≫ r) (act α ξ) := by rwa [hl, hr]
  have hm : c.left w ∈ locus (pull l ξ) (pull r ξ) :=
    reflect_locus α he hf hg _ _ ⟨W, c, w, rfl,
      ⟨comparePair α l c ξ ≪≫ he' ≪≫ (comparePair α r c ξ).symm⟩⟩
  obtain ⟨D, d, z, hz, ⟨i⟩⟩ := hm
  have eq := pt_eq d d i z
  rw [hz] at eq
  rw [← hl, ← hr]
  exact (pointOf_pullback l ξ (c.left w)).symm.trans
    (eq.trans (pointOf_pullback r ξ (c.left w)))

end PointGeometry

open PointGeometry

/-- An equivalence over the algebraically closed base suffices for a homeomorphism
on points and for properness of the target. -/
theorem properDMHomeomorphismStatement : ProperDMHomeomorphismStatement.{u} := by
  intro k _ _ F G α _ hf hg hs ht he
  let := hf.groupoids
  let := hg.groupoids
  have hc := closedMap α hf hg.toIsGroupoidStack hs
  have hsurj := PointGeometry.surjective α he ht hc
  have hinj := PointGeometry.injective α he hf.separated hs hf.finiteType.locallyOfFiniteType
  have := compact_points hf.finiteType
  have := hsurj.compactSpace (continuous_pointsMap α)
  exact ⟨(isHomeomorph_pointsMap_iff α).mpr ⟨hc, hinj, hsurj⟩,
    hg.isArtinStack, hs, finiteType_of_compact ht,
    universallyClosed α hf.universallyClosed hg.toIsGroupoidStack hsurj⟩

end Langlands.AlgebraicGeometry.Stacks
