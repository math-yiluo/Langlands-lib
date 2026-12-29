import Langlands.Ngo.Hitchin.FrameQuotientCocycle
import Langlands.Ngo.Hitchin.FrameQuotientFullyFaithful
import Langlands.GroupScheme.TorsorTwistDescent

/-! # The Picard groupoid as a quotient by change of frame -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.CategoryTheory.PseudofunctorPointFiber (restrict)

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) {T : Over (Spec (.of Ω))}
  [Smooth J.X.hom]

local notation "D" => markedParameterTests X J p x
local notation "M" => markedGroup X J p x

section
variable {P : FppfTorsor ((baseChange T.hom).obj (markedGroup X J p x).toGrp)}
  {Q : (markedParameterTests X J p x).Under T}

/-- Preserving frame differences implies equivariance on all points. -/
theorem equivariant_of_difference (z : P.X ⟶ (E.frameTorsor Q).X)
    (h : ∀ {Y : Over T} (v w : Y ⟶ T.iteratedSliceBackward.obj P.X),
      E.frameDifference Q (restrict (D).F ((D).forget E.universal) Q v ((E.frameRep Q).homEquiv z))
        (restrict (D).F ((D).forget E.universal) Q w ((E.frameRep Q).homEquiv z)) =
          quotientScalar T (M).toGrp P v w)
    {V : Over T.left} (g : V ⟶ ((baseChange T.hom).obj (M).toGrp).X) (v : V ⟶ P.X) :
    (g • v) ≫ z = g • (v ≫ z) := by
  have hv := h (T.iteratedSliceBackward.map v) (T.iteratedSliceBackward.map (g • v))
  rw [E.restrict_frameRep, E.restrict_frameRep, quotientScalar_point,
    P.difference_eq (show g • v = g • v from rfl)] at hv
  apply (E.frameRep Q).homEquiv.injective
  apply (E.differenceEquiv Q (Z := T.iteratedSliceBackward.obj V)
    ((E.frameRep Q).homEquiv (v ≫ z))).injective
  exact hv.trans (E.frameDifference_smul_point (Q := Q) g (v ≫ z)).symm

/-- Realize a lift with the prescribed differences as an isomorphism of torsors. -/
theorem exists_frameComparison (c : E.FrameLift Q (T.iteratedSliceBackward.obj P.X))
    (h : ∀ {Y : Over T} (v w : Y ⟶ T.iteratedSliceBackward.obj P.X),
      E.frameDifference Q (restrict (D).F ((D).forget E.universal) Q v c)
        (restrict (D).F ((D).forget E.universal) Q w c) = quotientScalar T (M).toGrp P v w) :
    ∃ i : P ⟶ E.frameTorsor Q,
      TwistBaseChange.point T.hom E.group.X P.X (i.iso.hom ≫ E.frameMap Q) = c.1 := by
  obtain ⟨z, rfl⟩ := (E.frameRep Q).homEquiv.surjective c
  let j : P.EquivariantMap (E.frameTorsor Q).X :=
    ⟨z, E.equivariant_of_difference (P := P) (Q := Q) z h⟩
  exact ⟨j.toHom (Q := E.frameTorsor Q), (E.frameRep_point (Q := Q) z).symm⟩

end

private def quotientIso {S : Scheme.{u}} {G : GroupScheme S} {U : Over S} [ModObj G.X U]
    {A B : QuotientObject G U} (f : A ⟶ B) : A ≅ B := asIso f

variable [IsAffineHom J.X.hom]

/-- Every equivariant torsor over the framed group comes from a Picard torsor. -/
theorem toFrameQuotientEssSurj (T : Over (Spec (.of Ω))) :
    (E.toFrameQuotient T).EssSurj := by
  let := E.framingAction
  let := TwistBaseChange.action T.hom (M).toGrp E.group.X
  constructor
  intro A
  obtain ⟨Q, c, hc, h⟩ := E.exists_quotientLift A.P A.a
  obtain ⟨i, hi⟩ := E.exists_frameComparison (P := A.P) (Q := Q) c h
  have he : i.iso.hom ≫ E.frameMap Q = A.a.hom :=
    (TwistBaseChange.point T.hom E.group.X A.P.X).injective (hi.trans hc)
  let f : A ⟶ (E.toFrameQuotient T).obj Q := ⟨i, he⟩
  exact ⟨Q, ⟨(quotientIso (A := A) (B := E.frameQuotientObject Q) f).symm⟩⟩

theorem toFrameQuotient_isEquivalence (T : Over (Spec (.of Ω))) :
    (E.toFrameQuotient T).IsEquivalence where
  faithful := (E.toFrameQuotientFullyFaithful T).faithful
  full := (E.toFrameQuotientFullyFaithful T).full
  essSurj := E.toFrameQuotientEssSurj T

/-- The Picard groupoid on each test is equivalent to the groupoid of
marked-group torsors with equivariant map to the framed group. -/
def frameQuotientEquivalence (T : Over (Spec (.of Ω))) :
    letI := E.framingAction
    (D).Under T ≌ QuotientObject.Fiber (M).toGrp E.group.X T := by
  let := E.framingAction
  have := E.toFrameQuotient_isEquivalence T
  exact (E.toFrameQuotient T).asEquivalence

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
