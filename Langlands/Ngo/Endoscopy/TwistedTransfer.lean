import Langlands.Ngo.Endoscopy.Data
import Langlands.Ngo.ToralTwist
import Langlands.Ngo.ToralTransfer

/-! Stable conjugacy transfer on the two twisted bases in Ngô §1.9. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard EtaleRightTorsor

universe u v w t

variable {S : Scheme.{u}}

/-- Read the charts of a twist in the frames of a reduction of its torsor. -/
def TwistedSpace.restrict {J K : Type t} [Group J] [Group K]
    {P : EtaleRightTorsor S J} {Q : EtaleRightTorsor S K} {g : J →* K}
    {Y : Over S} {a : K →* Aut Y} (B : TwistedSpace Q a) (c : ChangeOfGroup P Q g) :
    TwistedSpace P (a.comp g) where
  bundle := B.bundle
  chart {T} e := B.chart (c.map.app (op T) e)
  naturality {U T} h e x := by
    rw [← B.naturality, ← NatTrans.naturality_apply]
  changeFrame {T} e d x := by
    rw [c.map_act]
    exact B.changeFrame _ (g d) x

namespace TorsorDatum

variable {D : BasedDatum.{v,u,w}} {G : EtaleRightTorsor S (basedAutomorphisms D.datum D.base)}
  (d : TorsorDatum D G) (E : d.Associated) {R : Type u} [CommRing R]
  {f : S ⟶ Spec (.of R)}
  (A : ToralTwist f G (basedAutomorphisms D.datum D.base).subtype)
  (B : ToralTwist f E.Q (basedAutomorphisms d.H.datum d.H.base).subtype)

/-- The smaller Weyl group acts through the ambient Weyl group on the common characters. -/
theorem transferInclusion (R : Type u) [CommRing R] :
    toralInvariants R D.datum ≤ toralInvariants R d.H.datum := by
  intro p hp w
  have he : toralAction R d.H.datum w = toralAction R D.datum (kappaWeyl D d.κ w) := by
    exact congrArg (fun e : D.X ≃ₗ[ℤ] D.X => toralMap R e.toLinearMap)
      (weylInclusion_weight (kappaRootSubdatum D d.κ) w).symm
  rw [he]
  exact hp _

/-- In each common frame of the endoscopic reduction, `ν` is the split transfer. -/
def IsTransfer (ν : B.base.bundle ⟶ A.base.bundle) : Prop :=
  (B.base.restrict E.overH).IsTwistOf (A.base.restrict d.overG)
    ((Over.pullback f).map (toralTransfer R D.datum d.H.datum (d.transferInclusion R))) ν

end TorsorDatum

/-- Existence, uniqueness and finiteness of transfer from the endoscopic base. -/
def TwistedTransferStatement : Prop :=
  ∀ {S : Scheme.{u}} {D : BasedDatum.{v,u,w}}
    {G : EtaleRightTorsor S (basedAutomorphisms D.datum D.base)}
    (d : TorsorDatum D G) (E : d.Associated) {R : Type u} [CommRing R] [IsNoetherianRing R]
    {f : S ⟶ Spec (.of R)}
    (A : ToralTwist f G (basedAutomorphisms D.datum D.base).subtype)
    (B : ToralTwist f E.Q (basedAutomorphisms d.H.datum d.H.base).subtype),
    (∃! ν, d.IsTransfer E A B ν) ∧ ∀ ν, d.IsTransfer E A B ν → IsFinite ν.left

end Langlands.Ngo
