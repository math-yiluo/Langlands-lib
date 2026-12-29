import Langlands.Endoscopy.GeometricTransfer.KAngularProjection
import Langlands.Endoscopy.MW.KMatrix

/-! # A change of torus coordinates in a real matrix datum -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean SimultaneousTransfer Parameter Data
local notation "Γ" => GaloisSide ℝ
variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] {D : Coordinates conjugation A B}
  {P : Presentation D M} {L : TwistedMatrixLGroup RealWeil} {a : RealWeil → ComplexGL L.n}
  {E : EndoscopicDatum L a}

/-- A dual torus in the ambient dual group normalized by the twisted element
and by a homomorphic section of the real endoscopic extension. -/
structure NormalizingSection (E : EndoscopicDatum L a) (C : Characters M) where
  torus : ComplexDual M →* ComplexGL L.n
  continuous : ∀ f : RealWeil → ComplexDual M, (∀ q, Continuous fun w => f w q) →
    Continuous fun w => torus (f w)
  dual : ∀ x, torus x ∈ L.dual
  c : RealWeil →* ComplexGL L.n
  continuous_c : Continuous c
  mem : ∀ w, (c w, w) ∈ E.group
  action : ∀ w x, c w * torus x = torus (C.dualAction w x) * c w
  θ : M →* M
  twist : ∀ x, E.s * torus x = torus (dualMap θ x) * E.s

namespace NormalizingSection
variable {C : Characters M} (S : NormalizingSection E C)

/-- Multiply the section on the left by the angular cocycle. -/
def modify (v : M) : RealWeil →* ComplexGL L.n := MonoidHom.mk'
  (fun w => S.torus (C.weilLift v w) * S.c w) (by
    intro w t
    rw [C.weilLift_cocycle, map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (S.c w), S.action]
    simp only [mul_assoc])

theorem modify_apply (v : M) (w : RealWeil) : S.modify v w = S.torus (C.weilLift v w) * S.c w := rfl

theorem continuous_modify (v : M) : Continuous (S.modify v) :=
  (S.continuous _ (C.weilLift_continuous v)).mul S.continuous_c

theorem modify_mem (v : M) (w : RealWeil) : (S.modify v w, w) ∈ L.group := by
  have h := L.group.mul_mem (show (S.torus (C.weilLift v w), (1 : RealWeil)) ∈ L.group from
    S.dual _) (E.le (S.mem w))
  change (S.torus (C.weilLift v w) * S.c w, 1 * w) ∈ L.group at h
  rw [one_mul] at h
  exact h

theorem modify_action (v : M) (w : RealWeil) (x : ComplexDual M) :
    S.modify v w * S.torus x = S.torus (C.dualAction w x) * S.modify v w := by
  rw [modify_apply, mul_assoc, S.action, ← mul_assoc, ← map_mul, mul_comm (C.weilLift v w),
    map_mul, mul_assoc]

/-- Multiply the twisted semisimple element by the sign in the dual torus. -/
def element (t : M) : ComplexGL L.n := S.torus (minusOne t) * E.s

theorem element_mem (t : M) : S.element t * L.twist⁻¹ ∈ L.dual := by
  rw [element, mul_assoc]
  exact L.dual.mul_mem (S.dual _) E.s_mem

theorem element_action (t : M) (x : ComplexDual M) :
    S.element t * S.torus x = S.torus (dualMap S.θ x) * S.element t := by
  rw [element, mul_assoc, S.twist, ← mul_assoc, ← map_mul, mul_comm (minusOne t), map_mul, mul_assoc]

theorem conj (w : RealWeil) : E.s * S.c w = E.cocycle w * S.c w * E.s := by
  have h : E.s * S.c w * E.s⁻¹ = E.cocycle w * S.c w := congrArg Prod.fst (E.conj _ (S.mem w))
  exact mul_inv_eq_iff_eq_mul.mp h

theorem compatible (v t : M) (w : RealWeil)
    (h : minusOne t * dualMap S.θ (C.weilLift v w) =
      C.weilLift v w * C.dualAction w (minusOne t)) :
    S.element t * S.modify v w = E.cocycle w * S.modify v w * S.element t := by
  have hz : S.torus (C.dualAction w (minusOne t)) * E.cocycle w =
      E.cocycle w * S.torus (C.dualAction w (minusOne t)) :=
    (E.isCocycle.2.1 w).2 _ (S.dual _)
  have hk : S.torus (C.weilLift v w) * E.cocycle w = E.cocycle w * S.torus (C.weilLift v w) :=
    (E.isCocycle.2.1 w).2 _ (S.dual _)
  rw [element, modify_apply, mul_assoc, ← mul_assoc E.s, S.twist, mul_assoc _ E.s, S.conj,
    ← mul_assoc, ← map_mul, h, map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc _ (E.cocycle w), hz, mul_assoc (E.cocycle w), ← mul_assoc _ (E.cocycle w), hk,
    ← mul_assoc (S.c w), S.action]
  simp only [mul_assoc]

variable (U : NormalizingSection E P.source) (X : P.Difference)

/-- The two corrections preserve the chosen central cocycle itself. -/
theorem variation_conj (ha : ∀ l, (X.q l).val = l / U.θ l)
    (d : D.anti) (t : M) (ht : P.r t = d.val) (w : RealWeil) :
    U.element t * U.modify (X.exponent d t ht) w =
      E.cocycle w * U.modify (X.exponent d t ht) w * U.element t :=
  U.compatible _ _ _ (X.intertwines d t ht U.θ ha w)

end NormalizingSection
end Langlands.Endoscopy.GeometricTransfer.RealPhase
