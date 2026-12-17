import Langlands.Ngo.Hitchin.BunStack
import Langlands.Ngo.Hitchin.StackFamilyAtlas
import Langlands.Ngo.Hitchin.PicardComponents

/-! # The component set of the Picard stack of a single group scheme -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Stacks

namespace Langlands.Ngo.Hitchin

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) (H : CommGroupScheme X.left)
  {S : Over (Spec (.of k))}

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- The fibre of the curve family over the identity parameter is the curve itself. -/
def parameterFiberIso : Over.mk (𝟙 X.left) ≅ family X pt where
  hom := parameterFiber X (𝟙 pt)
  inv := Over.homMk (family X pt).hom (Category.comp_id _)
  hom_inv_id := by
    ext1
    exact Over.w (parameterFiber X (𝟙 pt))
  inv_hom_id := by
    ext1
    apply pullback.hom_ext
    · simp [parameterFiber, family]
      rw [← pullback.condition, Category.comp_id]
    · simp [parameterFiber, family]

lemma parameterFiber_comp (s : pt ⟶ S) :
    parameterFiber X (𝟙 pt) ≫ (Over.pullback X.hom).map s = parameterFiber X s := by
  ext1
  apply pullback.hom_ext <;> simp [parameterFiber]

private def restrictIso {Y : Scheme.{u}} (G : GroupScheme Y) {V W : Over Y} (i : V ≅ W) :
    FppfTorsor.Fiber G W ≌ FppfTorsor.Fiber G V :=
  CategoryTheory.Equivalence.mk (FppfTorsor.reindex G i.hom) (FppfTorsor.reindex G i.inv)
    ((FppfTorsor.reindexComp G i.inv i.hom) ≪≫
      eqToIso (congrArg (FppfTorsor.reindex G) i.inv_hom_id) ≪≫ FppfTorsor.reindexId G W).symm
    ((FppfTorsor.reindexComp G i.hom i.inv) ≪≫
      eqToIso (congrArg (FppfTorsor.reindex G) i.hom_inv_id) ≪≫ FppfTorsor.reindexId G V)

/-- Evaluate the bundle groupoid over the ground field on the original curve. -/
def picardPointEquivalence : (bunStack X H.toGrp).obj (.mk (op pt)) ≌ FppfTorsor H.toGrp :=
  (bunStackEquivalence X H.toGrp pt).symm.trans <|
    (restrictIso H.toGrp (parameterFiberIso X)).trans
      (FppfTorsor.changeGroupEquivalence (baseChangeIdIso H.toGrp))

/-- Evaluation of a restricted family agrees with taking its Picard fibre. -/
def picardPointRestrict (s : pt ⟶ S) (P : Bun X H.toGrp S) :
    (picardPointEquivalence X H).functor.obj
      ((bunStackEquivalence X H.toGrp pt).functor.obj ((Bun.restrict X H.toGrp s).obj P)) ≅
        (picardFiber X H s).obj P :=
  (FppfTorsor.changeGroupFunctor (baseChangeIdIso H.toGrp)).mapIso <|
    ((FppfTorsor.reindexComp H.toGrp (parameterFiber X (𝟙 pt))
      ((Over.pullback X.hom).map s)).app P) ≪≫
    eqToIso (congrArg (fun i => (FppfTorsor.reindex H.toGrp i).obj P) (parameterFiber_comp X s))

/-- The presheaf of isomorphism classes of families of torsors. -/
abbrev picardIsoClasses := isoClasses (bunStack X H.toGrp)

local notation "b₀" => 𝟙 (Spec (CommRingCat.of k))

/-- The class of a torsor in the fibre of the stack over the ground field. -/
def picardPointClass (P : FppfTorsor H.toGrp) : (picardIsoClasses X H).obj (op pt) :=
  classOf (F := bunStack X H.toGrp) ((picardPointEquivalence X H).inverse.obj P)

theorem picardPointClass_fiber (s : pt ⟶ S) (P : Bun X H.toGrp S) :
    picardPointClass X H ((picardFiber X H s).obj P) =
      (picardIsoClasses X H).map s.op
        (classOf (F := bunStack X H.toGrp) ((bunStackEquivalence X H.toGrp S).functor.obj P)) := by
  let E := picardPointEquivalence X H
  let Q := (bunStackEquivalence X H.toGrp pt).functor.obj ((Bun.restrict X H.toGrp s).obj P)
  exact Quotient.sound ⟨(E.inverse.mapIso (picardPointRestrict X H s P)).symm ≪≫
    (E.unitIso.app Q).symm⟩

/-- Send torsors to the connected-family classes of their points. -/
def picardToFamily : picardComponents X H → familyComponents (picardIsoClasses X H) b₀ :=
  Quot.lift (fun P => familyClass _ _ (picardPointClass X H P)) (by
    intro P Q h
    cases h with
    | iso i =>
      exact congrArg (familyClass _ _) (Quotient.sound
        ⟨(picardPointEquivalence X H).inverse.mapIso i⟩)
    | @family T _ s t P =>
      rw [picardPointClass_fiber, picardPointClass_fiber]
      have hs (r : pt ⟶ T) : r ≫ (Over.homMk T.hom (Category.comp_id _) : T ⟶ pt) = 𝟙 _ := by
        ext1
        exact Over.w r
      exact Quot.sound (.pair _ s t (hs s) (hs t) _))

private def pointToPicard : (picardIsoClasses X H).obj (op pt) → picardComponents X H :=
  Quotient.lift (fun P => picardClass X H ((picardPointEquivalence X H).functor.obj P)) (by
    intro P Q h
    obtain ⟨i⟩ := h
    exact picardClass_iso X H ((picardPointEquivalence X H).functor.mapIso i))

private theorem pointToPicard_fiber (s : pt ⟶ S) (P : Bun X H.toGrp S) :
    pointToPicard X H ((picardIsoClasses X H).map s.op
      (classOf (F := bunStack X H.toGrp) ((bunStackEquivalence X H.toGrp S).functor.obj P))) =
        picardClass X H ((picardFiber X H s).obj P) :=
  picardClass_iso X H (picardPointRestrict X H s P)

/-- Specializing representatives gives the inverse map to torsor components. -/
def familyToPicard : familyComponents (picardIsoClasses X H) b₀ → picardComponents X H :=
  Quot.lift (pointToPicard X H) (by
    intro P Q h
    cases h with
    | @pair T _ π s t _ _ η =>
      refine Quotient.inductionOn η fun V => ?_
      let P := (bunStackEquivalence X H.toGrp T).inverse.obj V
      exact (pointToPicard_fiber X H s P).trans <|
        (picardClass_family X H s t P).trans (pointToPicard_fiber X H t P).symm)

/-- The connected-family descriptions agree without any atlas hypothesis. -/
def picardFamilyEquiv : picardComponents X H ≃ familyComponents (picardIsoClasses X H) b₀ where
  toFun := picardToFamily X H
  invFun := familyToPicard X H
  left_inv := by
    intro c
    refine Quot.inductionOn c fun P => ?_
    exact picardClass_iso X H ((picardPointEquivalence X H).counitIso.app P)
  right_inv := by
    intro c
    refine Quot.inductionOn c fun z => Quotient.inductionOn z fun P => ?_
    exact congrArg (familyClass (picardIsoClasses X H) b₀)
      (Quotient.sound ⟨((picardPointEquivalence X H).unitIso.app P).symm⟩)

@[simp] theorem picardFamilyEquiv_class (P : FppfTorsor H.toGrp) :
    picardFamilyEquiv X H (picardClass X H P) =
      familyClass (picardIsoClasses X H) b₀ (picardPointClass X H P) := rfl

/-- For a locally finite type smooth scheme atlas over an algebraically
closed field these are the components of the topological space of classes. -/
def picardPointComponentsEquiv [IsAlgClosed k]
    (h : HasLocallyFiniteTypeSmoothSchemeAtlas (bunStack X H.toGrp)) :
    picardComponents X H ≃ pointComponents (picardIsoClasses X H) :=
  (picardFamilyEquiv X H).trans (isoClassesComponentsEquiv h b₀)

variable [IsAlgClosed k] (h : HasLocallyFiniteTypeSmoothSchemeAtlas (bunStack X H.toGrp))

include h in
theorem anisotropic_iff_finite_pointComponents :
    Anisotropic X H ↔ Finite (pointComponents (picardIsoClasses X H)) := by
  unfold Anisotropic
  exact ⟨fun _ => Finite.of_equiv _ (picardPointComponentsEquiv X H h),
    fun _ => Finite.of_equiv _ (picardPointComponentsEquiv X H h).symm⟩

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ Spec (.of k))

/-- Compare torsor components with connected families over any algebraically
closed extension, using the same presheaf of classes. -/
def picardGeometricFamilies :
    picardComponents X H ≃ familyComponents (picardIsoClasses X H) b :=
  (picardPointComponentsEquiv X H h).trans (isoClassesComponentsEquiv h b).symm

attribute [local instance] familyTopology

theorem picardGeometricFamilies_class (P : FppfTorsor H.toGrp) :
    picardGeometricFamilies X H h b (picardClass X H P) =
      familyClass (picardIsoClasses X H) b ((picardIsoClasses X H).map
        (Over.homMk b (Category.comp_id _) : Over.mk b ⟶ pt).op (picardPointClass X H P)) := by
  apply (isoClassesComponentsEquiv h b).injective
  rw [picardGeometricFamilies, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [picardPointComponentsEquiv, Equiv.trans_apply, picardFamilyEquiv_class,
    isoClassesComponentsEquiv_apply, isoClassesComponentsEquiv_apply]
  rw [toPointComponents_class, toPointComponents_class]
  erw [familyPoint_map (F := picardIsoClasses X H) (Over.homMk b (Category.comp_id _) : Over.mk b ⟶ pt)
    (picardPointClass X H P) (IsLocalRing.closedPoint Ω)]
  exact congrArg (fun x => ConnectedComponents.mk (familyPoint (picardPointClass X H P) x))
    (@Subsingleton.elim (Spec (.of k)) _ _ _)

end Langlands.Ngo.Hitchin
