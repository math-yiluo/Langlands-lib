import Langlands.Endoscopy.GeometricTransfer.KJointChange

/-! # Projection of a torus lift to a character presentation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation
open Langlands.Weil.Archimedean Principal SimultaneousTransfer LocalDuality
  Weighted TwistedConjugacy StableOrbit
local notation "Γ" => GaloisSide ℝ
variable {A B L M : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup L] [CommGroup M] {D : Coordinates conjugation A B}
  {P : Presentation D L}

/-- A homomorphism to the presenting torus given on characters. -/
structure LiftMap (P : Presentation D L) (M : Type) [CommGroup M] where
  source : Characters M
  a : L →* M
  equivariant : ∀ l, a (P.source.τ l) = source.τ (a l)

namespace LiftMap
variable (F : P.LiftMap M)

/-- Compose the homomorphism with the quotient by the presented subgroup. -/
def arrow : Arrow M P.r.ker where
  source := F.source
  target := P.relations
  p := F.a.comp P.r.ker.subtype
  equivariant n := F.equivariant n.val

def square : F.arrow.Square P.arrow where
  a := F.a
  b := MonoidHom.id _
  source := F.equivariant
  target _ := rfl
  comm _ := rfl

/-- A lift of the centralizer cocycle to a cocycle upstairs, together with
an element of the presenting torus implementing the change of representative. -/
structure Lift (c : Cocycle Γ A) where
  e : Γ → M →* ℂˣ
  v : L →* ℂˣ
  regular : IsLocallyConstant e
  cocycle : ∀ g h, e (g * h) = e g * F.source.points g (e h)
  comparison : ∀ g, (e g).comp F.a = P.inclusion.incl (c.val g) * (v⁻¹ * P.source.points g v)

namespace Lift
variable {F} {c : Cocycle Γ A} (s : F.Lift c)

def x : Arrow.X M P.r.ker := (s.e, s.v.comp P.r.ker.subtype)

theorem projects : F.square.geometric.push s.x =
    P.inclusion.push c * P.geometric.boundary s.v := by
  apply Prod.ext
  · funext g
    exact s.comparison g
  · change s.v.comp P.r.ker.subtype = 1 * s.v.comp P.r.ker.subtype
    exact (one_mul (s.v.comp P.r.ker.subtype)).symm

theorem cycle : F.arrow.geometric.IsCycle s.x := by
  refine ⟨s.regular, s.cocycle, fun g => ?_⟩
  change P.geometric.d ((s.e g).comp F.a) = (P.geometric.d s.v)⁻¹ *
    P.geometric.act₁ g (P.geometric.d s.v)
  erw [s.comparison, map_mul, P.inclusion.killed, one_mul, map_mul, map_inv P.geometric.d s.v]
  exact congrArg ((P.geometric.d s.v)⁻¹ * ·) (P.geometric.equivariant g s.v)

variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
  [Module.Free ℤ (Additive L)] [Module.Finite ℤ (Additive L)]
  [Module.Free ℤ (Additive P.r.ker)] [Module.Finite ℤ (Additive P.r.ker)]

theorem pair (hc : IsLocallyConstant c.val) (d : D.anti) (m : L) (hm : P.r m = d.val) :
    F.arrow.pairing.pair s.x ((P.pull F.square).push (P.halfMap.push (P.lift d m hm))) =
      D.character d (lcClass c hc) := by
  have h := P.natural F.square s.x _ s.cycle (P.halfMap.cycle (P.cycle d m hm))
  have hp := F.square.geometric.cycle s.cycle
  rw [s.projects] at hp h
  rw [h, P.logPairing.change_left _ _ _ (P.inclusion.cycle c hc)
    (P.halfMap.cycle (P.cycle d m hm)) hp, ← P.weil_character d m hm]
  exact (P.inclusion.character_class P.logPairing (P.halfMap.cycle (P.cycle d m hm)) c hc).symm

end Lift
end LiftMap
end Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation
