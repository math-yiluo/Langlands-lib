import Langlands.Ngo.Hitchin.KernelGluingLocal

/-! # Local reductions of isomorphic objects and of kernel products -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.KernelGluing

attribute [local instance] TwistBaseChange.action

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)} (d : FormalDisc X t) (A : CommAlgCat.{u} Ω)
  {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H)
  [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom]

/-- Isomorphic pairs on the disc have related framed torsors. -/
theorem discFramed_rel_of_iso (hP : PuncturedIso d A j) {R R' : DiscPairs d A j} (e : R ≅ R') :
    (discFramed d A j hP R).Rel (discFramed d A j hP R') := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  refine ⟨e.hom.e.changeGroup (d.groupComparison A J.toGrp).symm, ?_⟩
  rw [discFramed_frame, discFramed_frame]
  change frameHom d A j hP R ≫ e.hom.e.iso.hom = _
  refine (frameHom_eq d A j hP R' _ ?_).symm
  rw [Category.assoc, e.hom.comm, frameHom_a]

/-- The restriction of the map of an object of the stack kernel sends the canonical frame
to the unit, evaluated on the family. -/
theorem point_frame (hP : PuncturedIso d A j)
    (R : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A)) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    (show (Over.map (d.familyMap A)).obj (Over.mk (puncture (k := CommRingCat.of Ω) A).left) ⟶
        ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp).X from
      TwistBaseChange.point (d.familyMap A) R.P.X _ (frameHom d A j hP (restrictDisc d A j R)) ≫
        R.a.hom) = 1 := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  rw [← TwistBaseChange.point_map]
  change baseChangePointsEquiv (d.familyMap A) ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp)
    _ (frameHom d A j hP (restrictDisc d A j R) ≫ (restrictDisc d A j R).a.hom) = 1
  rw [frameHom_a, map_one]

/-- Restriction to the disc takes kernel products to products of framed torsors. -/
theorem discFramed_product (hP : PuncturedIso d A j)
    (R S Q : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A))
    (h : IsKernelProduct (Over.mk (projection X (Over.mk t))) j R S Q) :
    ∃ D : ContractedProduct (discFramed d A j hP (restrictDisc d A j R)).P
        (discFramed d A j hP (restrictDisc d A j S)).P,
      ((discFramed d A j hP (restrictDisc d A j R)).product
        (discFramed d A j hP (restrictDisc d A j S)) D).Rel
        (discFramed d A j hP (restrictDisc d A j Q)) := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  obtain ⟨D, i, hi⟩ := h
  let c := (d.groupComparison A J.toGrp).symm
  refine ⟨(D.pullback (d.familyMap A)).changeGroup c,
    (FppfTorsor.Hom.pullback i (d.familyMap A)).changeGroup c, ?_⟩
  change (lift (frameHom d A j hP (restrictDisc d A j R)) (frameHom d A j hP (restrictDisc d A j S)) ≫
    TwistBaseChange.binary (d.familyMap A) D.q) ≫ (Over.pullback (d.familyMap A)).map i.iso.hom =
    frameHom d A j hP (restrictDisc d A j Q)
  refine (frameHom_eq d A j hP (restrictDisc d A j Q) _ ?_).symm
  apply (baseChangePointsEquiv (d.familyMap A)
    ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp) _).injective
  rw [map_one]
  change TwistBaseChange.point (d.familyMap A) _ _
    (((lift (frameHom d A j hP (restrictDisc d A j R)) (frameHom d A j hP (restrictDisc d A j S)) ≫
      TwistBaseChange.binary (d.familyMap A) D.q) ≫ (Over.pullback (d.familyMap A)).map i.iso.hom) ≫
        (Over.pullback (d.familyMap A)).map Q.a.hom) = 1
  simp only [Category.assoc, ← Functor.map_comp]
  change TwistBaseChange.point (d.familyMap A) _ _
    (lift (frameHom d A j hP (restrictDisc d A j R)) (frameHom d A j hP (restrictDisc d A j S)) ≫
      TwistBaseChange.binary (d.familyMap A) (D.q ≫ i.iso.hom ≫ Q.a.hom)) = 1
  rw [TwistBaseChange.point_binary, hi, point_frame d A j hP R, point_frame d A j hP S, mul_one]

section Along
variable {S : Scheme.{u}} {G G' : GroupScheme S}

/-- An equivariant map along an isomorphism of groups, as a morphism of torsors after
changing the group of the source. -/
def homOfAlong (e : G ≅ G') {P : FppfTorsor G} {Q : FppfTorsor G'} (a : Along e.hom P Q) :
    P.changeGroup e ⟶ Q :=
  EquivariantMap.toHom (P := P.changeGroup e) (Q := Q) ⟨a.hom, fun g p => by
    rw [changeGroup_smul]
    refine (a.equivariant _ _).trans ?_
    rw [Category.assoc, inv_hom_hom, Category.comp_id]⟩

lemma homOfAlong_hom (e : G ≅ G') {P : FppfTorsor G} {Q : FppfTorsor G'} (a : Along e.hom P Q) :
    (homOfAlong e a).iso.hom = a.hom := rfl

/-- A section of a twice base-changed group scheme is the unit once its projection to the
original group scheme is. -/
lemma eq_one_of_fst_fst {T U : Scheme.{u}} (b₁ : T ⟶ S) (b₂ : U ⟶ T) {W : Over U}
    (K : GroupScheme S) (s : W ⟶ ((GroupScheme.baseChange b₂).obj ((GroupScheme.baseChange b₁).obj K)).X)
    (h : s.left ≫ pullback.fst _ b₂ ≫ pullback.fst K.X.hom b₁ =
      W.hom ≫ b₂ ≫ b₁ ≫ (1 : 𝟙_ (Over S) ⟶ K.X).left) : s = 1 := by
  apply eq_one_of_fst b₂ ((GroupScheme.baseChange b₁).obj K)
  apply pullback.hom_ext
  · rw [Category.assoc, h, Category.assoc, Category.assoc, one_left_fst]
    rfl
  · change (s.left ≫ pullback.fst _ b₂) ≫ ((GroupScheme.baseChange b₁).obj K).X.hom =
      (W.hom ≫ b₂ ≫ (1 : 𝟙_ (Over T) ⟶ ((GroupScheme.baseChange b₁).obj K).X).left) ≫
        ((GroupScheme.baseChange b₁).obj K).X.hom
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    erw [Over.w s]
    rw [Category.assoc, Category.assoc, Over.w]
    rfl

end Along

/-- A framed torsor with an equivariant map to the restriction of an object of the stack
kernel that sends the frame to the unit is related to the canonical local reduction. -/
theorem rel_discFramed_of_along (hP : PuncturedIso d A j)
    (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A))
    (y : Framed (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj J.toGrp) A) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    ∀ (a : Along (d.groupComparison A J.toGrp).hom y.P (F.P.pullback (d.familyMap A))),
    y.frame.left ≫ a.hom.left ≫ pullback.fst F.P.X.hom (d.familyMap A) ≫ F.a.hom.left ≫
        pullback.fst H.toGrp.X.hom (famMap X t A) =
      (puncture (k := CommRingCat.of Ω) A).left ≫ (discSpec (k := CommRingCat.of Ω) A).hom ≫
        d.map ≫ (η[H.toGrp.X] : 𝟙_ (Over (family X (Over.mk t)).left) ⟶ H.toGrp.X).left →
    y.Rel (discFramed d A j hP (restrictDisc d A j F)) := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  intro a h
  let gc := d.groupComparison A J.toGrp
  let e : y.P ⟶ (discFramed d A j hP (restrictDisc d A j F)).P :=
    ((y.P.changeGroupCancel gc).symm : y.P ⟶ (y.P.changeGroup gc).changeGroup gc.symm) ≫
      ((homOfAlong gc a).changeGroup gc.symm :
        (y.P.changeGroup gc).changeGroup gc.symm ⟶
          (F.P.pullback (d.familyMap A)).changeGroup gc.symm)
  refine ⟨e, ?_⟩
  change y.frame ≫ 𝟙 _ ≫ a.hom = frameHom d A j hP (restrictDisc d A j F)
  rw [Category.id_comp]
  refine (frameHom_eq d A j hP (restrictDisc d A j F) (y.frame ≫ a.hom) ?_).symm
  apply eq_one_of_fst_fst (famMap X t A) (d.familyMap A) H.toGrp
  have h2 : (restrictDisc d A j F).a.hom.left ≫ pullback.fst _ (d.familyMap A) =
      pullback.fst _ _ ≫ F.a.hom.left := EquivariantMap.pullback_fst F.a (d.familyMap A)
  have h3 := congrArg (fun m => y.frame.left ≫ a.hom.left ≫ m ≫
    pullback.fst H.toGrp.X.hom (famMap X t A)) h2
  simp only at h3
  refine Eq.trans ?_ (h3.trans ?_)
  · simp only [Over.comp_left, Category.assoc]
    rfl
  · simp only [Category.assoc]
    refine h.trans ?_
    rw [FormalDisc.familyMap_snd_assoc]
    rfl

end Langlands.Ngo.Hitchin.KernelGluing
