import Langlands.Ngo.Hitchin.RigidifiedResidual
import Langlands.Ngo.Hitchin.ResidualRepresentatives
import Langlands.Ngo.Hitchin.FrameQuotientStack

/-! # Framed presentations of global Picard families -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks.PointGeometry
open Langlands.CategoryTheory.PseudofunctorPointFiber (restrict)
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  {U V : Over (Spec (.of Ω))}

local notation "T₀" => Over.mk (𝟙 (Spec (CommRingCat.of Ω)))
local notation "r₀" => reindex J.toGrp (Iso.inv (parameterTestId X p))

/-- Evaluate an unframed family at a rational point, identifying the test
curve at the identity with the original curve over the parameter. -/
def parameterValue (A : Obj (parameterStack X J p) U) (j : T₀ ⟶ U) : Picard X J p :=
  (r₀).obj (ArrowDescent.tor (pull (F := parameterStack X J p) j A))

namespace RigidifiedRepresentation

variable [Smooth J.X.hom] (E : RigidifiedRepresentation X J p x)
  (A : Obj (parameterStack X J p) U)

local notation "M" => CommGroupScheme.toGrp (markedGroup X J p x)
local notation "D" => markedParameterTests X J p x

local instance frameGroupSmooth : Smooth (M).X.hom :=
  MorphismProperty.pullback_snd (P := @Smooth) _ (mark X x) (centralizer_smooth X J p)

/-- The family of orbits associated with the unframed family. -/
abbrev orbitFamily :
    letI := E.framingAction
    Obj (QuotientObject.quotient M E.group.X) U := E.frameQuotientObject A

theorem orbitFamily_eq : E.orbitFamily A = act E.toFrameQuotientStack A := rfl

private def liftAt (j : V ⟶ U) (s : Over.mk j.left ⟶ (E.frameTorsor A).X) :
    E.FrameLift A (Over.mk j) :=
  restrict (D).F ((D).forget E.universal) A
    (U.iteratedSliceEquiv.unitIso.app (Over.mk j)).hom ((E.frameRep A).homEquiv s)

private lemma liftAt_left (j : V ⟶ U) (s : Over.mk j.left ⟶ (E.frameTorsor A).X) :
    s.left ≫ (E.frameMap A).left ≫ Limits.pullback.fst E.group.X.hom U.hom =
      (E.liftAt A j s).1.left := by
  let w := (U.iteratedSliceEquiv.unitIso.app (Over.mk j)).hom
  change _ = (w.left ≫ ((E.frameRep A).homEquiv s).1).left
  rw [E.frameRep_point]
  change _ = 𝟙 V.left ≫ (s.left ≫ (E.frameMap A).left) ≫ Limits.pullback.fst E.group.X.hom U.hom
  rw [Category.id_comp, Category.assoc]

/-- A section of the frame torsor on a test provides a single framed point
which presents both the quotient object and its underlying Picard object. -/
def framePresentation (j : V ⟶ U) (s : Over.mk j.left ⟶ (E.frameTorsor A).X) :
    letI := E.framingAction
    Σ z : V ⟶ E.group.X,
      (pull (F := QuotientObject.quotient M E.group.X) j (E.orbitFamily A) ≅
        QuotientObject.orbitAt M E.group.X z) ×
        (E.chartObj z ≅ pull (F := parameterStack X J p) j A) := by
  let := E.framingAction
  let c := E.liftAt A j s
  refine ⟨c.1, ?_, c.2⟩
  exact QuotientObject.pullIsoOfPoint M E.group.X (X := U) (Y := V) (E.orbitFamily A)
    j s c.1 (E.liftAt_left A j s)

/-- Every geometric specialization of the unframed family has a compatible
orbit presentation in the quotient by changes of frame. -/
theorem framePresentationAt [IsAlgClosed Ω] (j : T₀ ⟶ U) :
    letI := E.framingAction
    ∃ z : T₀ ⟶ E.group.X,
      Nonempty (pull (F := QuotientObject.quotient M E.group.X) j (E.orbitFamily A) ≅
        QuotientObject.orbitAt M E.group.X z) ∧
      Nonempty (E.unframedPoint z ≅ parameterValue A j) := by
  let := E.framingAction
  let P : ArrowDescent.Obj M U := E.frameTorsor A
  obtain ⟨s⟩ := geometric_section (ArrowDescent.tor (ArrowDescent.res j P))
  obtain ⟨z, i, e⟩ := E.framePresentation A j (ArrowDescent.proj j P s)
  exact ⟨z, ⟨i⟩, ⟨(r₀).mapIso ((Groupoid.isoEquivHom _ _).symm
    (ArrowDescent.lower e.hom))⟩⟩

end RigidifiedRepresentation
end Langlands.Ngo.Hitchin
