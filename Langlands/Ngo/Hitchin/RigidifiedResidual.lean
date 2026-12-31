import Langlands.Ngo.Hitchin.ResidualFrames
import Langlands.Ngo.Hitchin.GeometricFrameQuotient
import Langlands.Ngo.Hitchin.FramingReassociation

/-! # The rigidified Picard group as the global factor of the residual quotient -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
open DiscProduct Framing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

section
variable {S : Scheme.{u}} (X : Over S) {A : Over S} {C : Over X.left} (p : Parameter X C A)

/-- The test curve at the identity of the parameter scheme is the original
curve family, including its map to the coefficient scheme. -/
def parameterTestId : (parameterTests X p).obj (Over.mk (𝟙 A.left)) ≅ Over.mk p.left :=
  let e : (Over.map A.hom).obj (Over.mk (𝟙 A.left)) ≅ A := Over.isoMk (Iso.refl A.left) rfl
  Over.isoMk ((Over.forget _).mapIso ((Over.pullback X.hom).mapIso e)) rfl

end

namespace RigidifiedRepresentation

open private sections from Langlands.Ngo.Hitchin.GeometricFrameQuotient
open private reindex_equiv from Langlands.Ngo.Hitchin.FramingReassociation

attribute [local instance] commTest

private def reindexProductIso {S : Scheme.{u}} (G : CommGroupScheme S) {A B : Over S}
    (f : A ⟶ B) {P Q : Fiber G.toGrp B} (U : ContractedProduct P Q)
    (W : ContractedProduct ((reindex G.toGrp f).obj P) ((reindex G.toGrp f).obj Q)) :
    W.Q ≅ (reindex G.toGrp f).obj U.Q := by
  let V := (U.pullback f.left).changeGroup (groupComparison G.toGrp f)
  exact (Groupoid.isoEquivHom _ _).symm (W.map V (𝟙 _) (𝟙 _))

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} [Smooth J.X.hom] {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x)
  (D : GroupScheme (Spec (.of Ω))) (Y : Over (Spec (.of Ω)))
  (L : SchemeAction D Y) (g : D.X ⟶ E.group.X) (hg : IsMonHom g)

local notation "T₀" => Over.mk (𝟙 (Spec (CommRingCat.of Ω)))
local notation "r₀" => reindex J.toGrp (Iso.inv (parameterTestId X p))

/-- Equip a local scheme action with the framed Picard factor and the two
homomorphisms for changes of frame and gluing. -/
def residualProduct : ResidualProduct (Spec (.of Ω)) where
  localGroup := D
  localSpace := Y
  localAction := L
  frames := (markedGroup X J p x).toGrp
  framed := E.group
  glue := g
  glue_mul := hg
  marking := E.markingMap
  marking_mul := E.markingMap_isMonHom

/-- Value of a framed point on the original curve family. -/
def unframedPoint (z : T₀ ⟶ E.group.X) : Picard X J p :=
  (r₀).obj (E.frameAt z).torsor

private def unframedIso (P : rigidifiedFiber X J p x T₀) (z : T₀ ⟶ E.group.X)
    (h : E.point P = z) : (r₀).obj P.torsor ≅ E.unframedPoint z := by
  let i := (Groupoid.isIsomorphic_iff_nonempty_hom.mp
    ((E.point_eq_iff P (E.frameAt z)).mp (h.trans (E.point_frameAt z).symm))).some
  exact (r₀).mapIso ((Groupoid.isoEquivHom _ _).symm i.torsorMap)

omit [Smooth J.X.hom] in
theorem unframedPoint_cover [IsAlgClosed Ω] (Q : Picard X J p) :
    ∃ z, Nonempty (E.unframedPoint z ≅ Q) := by
  have : (r₀).IsEquivalence := reindex_equiv J.toGrp (parameterTestId X p).symm
  let P : Fiber J.toGrp ((parameterTests X p).obj T₀) := (r₀).objPreimage Q
  let m := testMark X x T₀
  obtain ⟨s⟩ := geometric_section (P.pullback m.hom)
  let R : rigidifiedFiber X J p x T₀ := ⟨P, sections m.hom P.X s⟩
  exact ⟨E.point R, ⟨(E.unframedIso R _ rfl).symm ≪≫ (r₀).objObjPreimageIso Q⟩⟩

def unframedArrows (z z' : T₀ ⟶ E.group.X) :
    (E.unframedPoint z ⟶ E.unframedPoint z') ≃
      {m : T₀ ⟶ (markedGroup X J p x).X // (m ≫ E.markingMap) * z = z'} := by
  have : (r₀).IsEquivalence := reindex_equiv J.toGrp (parameterTestId X p).symm
  letI := E.framingAction
  refine (((r₀).asEquivalence.fullyFaithfulFunctor.homEquiv
    (X := (E.frameAt z).torsor) (Y := (E.frameAt z').torsor)).symm.trans
      (E.frameArrows (E.frameAt z) (E.frameAt z'))).trans (Equiv.subtypeEquivRight fun m => ?_)
  rw [E.point_frameAt, E.point_frameAt, E.framingAction_apply]

omit [Smooth J.X.hom] in
theorem unframedProduct (z z' : T₀ ⟶ E.group.X)
    (W : ContractedProduct (E.unframedPoint z) (E.unframedPoint z')) :
    Nonempty (W.Q ≅ E.unframedPoint (z * z')) := by
  obtain ⟨A, _⟩ := E.product T₀ (E.frameAt z) (E.frameAt z')
  have h := E.point_product (E.frameAt z) (E.frameAt z') A
  rw [E.point_frameAt, E.point_frameAt] at h
  exact ⟨reindexProductIso J (parameterTestId X p).inv A W ≪≫
    E.unframedIso ((E.frameAt z).product (E.frameAt z') A) _ h⟩

/-- A smooth rigidified representation gives the required global frame model
at the identity test over an algebraically closed field. -/
def residualFrameModel [IsAlgClosed Ω] :
    (E.residualProduct D Y L g hg).FrameModel T₀ (centralizer X J p).toGrp where
  obj := E.unframedPoint
  cover := E.unframedPoint_cover
  arrows := E.unframedArrows
  product := E.unframedProduct

end RigidifiedRepresentation
end Langlands.Ngo.Hitchin
