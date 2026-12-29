import Langlands.Ngo.Hitchin.FrameOrbitFiber
import Langlands.Ngo.Hitchin.FrameQuotientGeometry
import Langlands.AlgebraicGeometry.Stacks.PointFiberCharts
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # An étale atlas for the Picard stack by restriction of the framed family -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.AlgebraicSpace (schemeYoneda schemeToSpace HasAtlasProperty)

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

section
variable {B : Scheme.{u}} {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1}}
  {U V : Over B} {A : F.obj (.mk (op V))}

/-- Test a prospective étale atlas after a smooth surjective presentation. -/
private theorem etale_of_presentation [∀ T : Over B, IsGroupoid (F.obj (.mk (op T)))]
    (hd : HasSchemeDiagonal F) (ha : IsSmoothSurjectivePresentation F A)
    (ξ : F.obj (.mk (op U))) (W : Over V.left)
    (e : (schemeYoneda V.left).obj W ≅ pointFiberPresheaf F ξ A)
    (he : Etale W.hom) (hs : Surjective W.hom) : IsPresentation F @Etale ξ := by
  intro T Q
  obtain ⟨P, ⟨p⟩⟩ := hd.pointFiber ξ Q
  obtain ⟨Z, ⟨z⟩, hz, hz'⟩ := ha T Q
  let Y := T.iteratedSliceBackward.obj Z
  let c := pointEquiv z Z (𝟙 Z)
  let I : (Over.pullback Y.hom.left).obj P ≅ (Over.pullback c.1.left).obj W :=
    (schemeYoneda _).preimageIso
      (pullbackRepresentationIso ξ Y.hom p ≪≫ pointFiberPresheafIsoOfTestIso ξ c.2.symm ≪≫
        (pullbackRepresentationIso ξ c.1 e).symm)
  have hI : I.hom.left ≫ pullback.snd W.hom c.1.left = pullback.snd P.hom Z.hom := I.hom.w
  have : IsIso I.hom.left := inferInstanceAs (IsIso ((Over.forget _).map I.hom))
  have hZ : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) Z.hom :=
    ⟨⟨hz', inferInstance⟩, inferInstance⟩
  refine ⟨(schemeToSpace _).obj P, ⟨p⟩, HasAtlasProperty.of_scheme P ⟨?_, ?_⟩⟩
  · apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Etale) hZ
    rw [← hI]
    infer_instance
  · apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Surjective) hZ
    rw [← hI]
    infer_instance

end

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) [Smooth J.X.hom] [IsAffineHom J.X.hom]

local notation "F" => parameterStack X J p

theorem chartObj_etale {U : Over (Spec (.of Ω))} (i : U ⟶ E.group.X)
    (he : Etale (E.frameOrbit i).left) (hs : Surjective (E.frameOrbit i).left) :
    IsPresentation (F) @Etale (E.chartObj i) := by
  let : ∀ T : Over (Spec (.of Ω)), IsGroupoid ((F).obj (.mk (op T))) :=
    E.parameterArtinStack.groupoids
  exact etale_of_presentation E.parameterAffineDiagonal.hasSchemeDiagonal E.presentation
    (E.chartObj i) (Over.mk (E.frameOrbit i).left) (E.orbitFiberIso i) he hs

variable [IsAlgClosed Ω]
  (P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t))) (centralizer X J p))
  (h : HasLocallyConstantSections (Over.mk (projection X (Over.mk t))) (centralizer X J p))

/-- A choice of family of framed classes giving a surjective étale atlas after forgetting the frame. -/
def etaleChart : Σ U : Over (Spec (.of Ω)), U ⟶ E.group.X :=
  ⟨(E.exists_frameOrbit_cover P h).choose, (E.exists_frameOrbit_cover P h).choose_spec.choose⟩

theorem etaleChart_presentation : IsPresentation (F) @Etale (E.chartObj (E.etaleChart P h).2) :=
  E.chartObj_etale _ (E.exists_frameOrbit_cover P h).choose_spec.choose_spec.1
    (E.exists_frameOrbit_cover P h).choose_spec.choose_spec.2

include E P h in
/-- Deligne–Mumford property at a fixed geometric parameter. -/
theorem parameterDeligneMumford : IsDeligneMumford (F) :=
  ⟨E.parameterArtinStack.toIsGroupoidStack, E.parameterArtinStack.diagonal,
    ⟨(E.etaleChart P h).1, E.chartObj (E.etaleChart P h).2, E.etaleChart_presentation P h⟩⟩

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
