import Langlands.AlgebraicGeometry.Stacks.CoarseSpace
import Langlands.AlgebraicGeometry.Stacks.PointFiberCharts
import Langlands.Ngo.Hitchin.FamilyComponents

/-! # Family atlases from represented point fibres -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks
open Langlands.CategoryTheory.PseudofunctorPointFiber (pullIso)

namespace Langlands.Ngo.Hitchin

variable {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
  {U T : Over S} {ξ : F.obj (.mk (op U))} {η : F.obj (.mk (op T))}

/-- Forget isomorphisms in the universal pair, retaining the represented
scheme as a smooth cover of the overlap in the presheaf of classes. -/
def familyOverlapOfPointFiber {P : Over T.left}
    (e : (AlgebraicSpace.schemeYoneda T.left).obj P ≅ pointFiberPresheaf F ξ η)
    (hs : Smooth P.hom) (hp : Surjective P.hom) :
    FamilyOverlap (F := isoClasses F) (classOf ξ) (classOf η) where
  scheme := (T.iteratedSliceBackward.obj P).left
  chart := (pointEquiv e P (𝟙 P)).1
  test := (T.iteratedSliceBackward.obj P).hom
  smooth := hs
  surjective := hp
  eq := Quotient.sound ⟨(pointEquiv e P (𝟙 P)).2⟩
  lift := by
    intro W a b h
    have he : Nonempty (restrictObj a ξ ≅ restrictObj b η) := Quotient.exact h
    obtain ⟨c⟩ := he
    let Z : Over T.left := Over.mk b.left
    let j : (T.iteratedSliceBackward.obj Z).left ⟶ W := Over.homMk (𝟙 W.left) (by
      change 𝟙 W.left ≫ W.hom = b.left ≫ T.hom
      rw [Category.id_comp, Over.w])
    have hj : j ≫ b = (T.iteratedSliceBackward.obj Z).hom := by
      ext1
      exact Category.id_comp b.left
    let y : PointFiberPoints F ξ η Z :=
      ⟨j ≫ a, pullIso c j (j ≫ a) (T.iteratedSliceBackward.obj Z).hom rfl hj⟩
    let g := (pointEquiv e Z).symm y
    have hg : g.left ≫ P.hom = b.left := Over.w g
    have hg' : g.left ≫ P.hom ≫ T.hom = W.hom := by
      rw [← Category.assoc, hg, Over.w]
    refine ⟨Over.homMk g.left hg', ?_, ?_⟩
    · ext1
      change g.left ≫ universalMap e = a.left
      rw [← pointEquiv_fst_left, show pointEquiv e Z g = y from Equiv.apply_symm_apply _ _]
      change (𝟙 W.left) ≫ a.left = a.left
      exact Category.id_comp _
    · ext1
      exact hg

/-- A smooth scheme presentation gives a family atlas on classes. -/
def familyAtlasOfPresentation (h : IsSmoothSurjectivePresentation F ξ) :
    FamilyAtlas (isoClasses F) where
  chart := U
  obj := classOf ξ
  cover := by
    intro V z
    apply Classical.choice
    refine Quotient.inductionOn z fun t => ?_
    obtain ⟨P, ⟨e⟩, hs, hp⟩ := h V t
    exact ⟨familyOverlapOfPointFiber e hs hp⟩

/-- Local finite type is inherited from the original scheme chart. -/
theorem exists_familyAtlas (h : HasLocallyFiniteTypeSmoothSchemeAtlas F) :
    ∃ A : FamilyAtlas (isoClasses F), LocallyOfFiniteType A.chart.hom := by
  obtain ⟨V, v, hV, hv⟩ := h
  exact ⟨familyAtlasOfPresentation hv, hV⟩

variable {k Ω : Type u} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω]
  {G : LocallyDiscrete (Over (Spec (.of k)))ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
  (h : HasLocallyFiniteTypeSmoothSchemeAtlas G) (b : Spec (.of Ω) ⟶ Spec (.of k))

include h in
/-- The comparison with topological components of the presheaf of classes
is bijective over each algebraically closed extension. -/
theorem bijective_toPointComponents_isoClasses :
    Function.Bijective (toPointComponents (isoClasses G) b) := by
  obtain ⟨A, hA⟩ := exists_familyAtlas h
  exact (A.componentsEquiv b).bijective

/-- The comparison equivalence, with no dependence of the forward map on
the choice of presentation. -/
def isoClassesComponentsEquiv :
    familyComponents (isoClasses G) b ≃ pointComponents (isoClasses G) :=
  Equiv.ofBijective _ (bijective_toPointComponents_isoClasses h b)

@[simp] theorem isoClassesComponentsEquiv_apply (c : familyComponents (isoClasses G) b) :
    isoClassesComponentsEquiv h b c = toPointComponents (isoClasses G) b c := rfl

end Langlands.Ngo.Hitchin
