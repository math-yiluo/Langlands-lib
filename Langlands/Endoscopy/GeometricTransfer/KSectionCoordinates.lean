import Langlands.Endoscopy.GeometricTransfer.KChangedDatum

/-! # Dual coordinates of a section relative to a fixed source section -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean SimultaneousTransfer Parameter Data
local notation "Γ" => GaloisSide ℝ
variable {A B M N : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] [CommGroup N] {D : Coordinates conjugation A B}
  {P : Presentation D M} {L : TwistedMatrixLGroup RealWeil} {a : RealWeil → ComplexGL L.n}
  {E : EndoscopicDatum L a}

namespace NormalizingSection
variable {C : Characters M} (S : NormalizingSection E C)

/-- The first coordinate compares a fixed source homomorphism with the endoscopic
section. The second removes the twist from the twisted element. -/
def Represents (n : RealWeil →* ComplexGL L.n) (b : Arrow.Y M M) : Prop :=
  (∀ w, n w = S.torus (b.1 w) * S.c w) ∧ E.s = S.torus b.2 * L.twist

variable {S} {n : RealWeil →* ComplexGL L.n} {b : Arrow.Y M M}

theorem Represents.unique {b' : Arrow.Y M M} (h : S.Represents n b) (h' : S.Represents n b')
    (hi : Function.Injective S.torus) : b = b' := by
  refine Prod.ext (funext fun w => hi (mul_right_cancel ((h.1 w).symm.trans (h'.1 w)))) ?_
  exact hi (mul_right_cancel (h.2.symm.trans h'.2))

theorem Represents.cocycle (h : S.Represents n b) (hi : Function.Injective S.torus)
    (w v : RealWeil) : b.1 (w * v) = b.1 w * C.dualAction w (b.1 v) := by
  apply hi
  apply mul_right_cancel (b := S.c (w * v))
  rw [← h.1, map_mul, h.1 w, h.1 v, map_mul, map_mul, mul_assoc, ← mul_assoc (S.c w), S.action]
  simp only [mul_assoc]

theorem Represents.defect (h : S.Represents n b) (w : RealWeil) (hc : L.twist * n w = n w * L.twist) :
    S.torus ((b.2 * b.1 w) / (dualMap S.θ (b.1 w) * C.dualAction w b.2)) = E.cocycle w := by
  have hz : S.torus (dualMap S.θ (b.1 w)) * E.cocycle w =
      E.cocycle w * S.torus (dualMap S.θ (b.1 w)) := (E.isCocycle.2.1 w).2 _ (S.dual _)
  have e : S.torus b.2 * (n w * L.twist) = E.s * n w := by rw [h.2, mul_assoc, hc]
  rw [h.1, ← mul_assoc E.s, S.twist, mul_assoc _ E.s, S.conj, h.2, mul_assoc (E.cocycle w),
    ← mul_assoc (S.c w), S.action, ← mul_assoc _ (E.cocycle w), hz] at e
  erw [div_eq_mul_inv (b.2 * b.1 w), map_mul, map_inv S.torus, mul_inv_eq_iff_eq_mul,
    map_mul, map_mul]
  apply mul_right_cancel (b := S.c w * L.twist)
  simpa only [mul_assoc] using e

variable {U : NormalizingSection E P.source} (X : P.Difference) (F : P.LiftMap N)

private theorem map_difference (ha : ∀ m, (X.q m).val = m / U.θ m) (z : ComplexDual M) :
    dualMap F.arrow.p (dualMap X.q z) = dualMap F.a (z / dualMap U.θ z) := by
  apply MonoidHom.ext
  intro q
  change z ((q.comp F.arrow.p).comp X.q) = z (q.comp F.a) / z ((q.comp F.a).comp U.θ)
  rw [← map_div]
  apply congrArg z
  apply MonoidHom.ext
  intro m
  change q (F.a (X.q m).val) = q (F.a m) / q (F.a (U.θ m))
  rw [ha, map_div, map_div]

private theorem solve {G : Type} [CommGroup G] (a b c d : G) (h : a * b / (c * d) = 1) :
    b / c = a⁻¹ * d := by
  rw [div_eq_one] at h
  apply div_eq_iff_eq_mul.mpr
  apply mul_left_cancel (a := a)
  rw [h, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_comm]

theorem Represents.cycle (h : U.Represents n b) (ha : ∀ m, (X.q m).val = m / U.θ m)
    (hi : Function.Injective U.torus) (hr : ∀ q, Continuous fun w => b.1 w q)
    (hc : ∀ w, L.twist * n w = n w * L.twist)
    (hz : ∀ w z, U.torus z = E.cocycle w → dualMap F.a z = 1) :
    F.arrow.dual.IsCycle (X.project F b) := by
  refine ⟨fun q => hr (q.comp X.q), fun w v => ?_, fun w => ?_⟩
  · change dualMap X.q (b.1 (w * v)) = dualMap X.q (b.1 w) *
      P.relations.dualAction w (dualMap X.q (b.1 v))
    rw [h.cocycle hi, map_mul, P.source.dualAction_map P.relations X.q X.equivariant]
  · change dualMap F.arrow.p (dualMap X.q (b.1 w)) =
      (dualMap F.a b.2)⁻¹ * F.source.dualAction w (dualMap F.a b.2)
    have e := hz w _ (h.defect w (hc w))
    erw [map_div (dualMap F.a), map_mul, map_mul,
      P.source.dualAction_map F.source F.a F.equivariant] at e
    erw [map_difference X F ha, map_div (dualMap F.a)]
    exact solve (dualMap F.a b.2) _ _ _ e

theorem Represents.varied (h : U.Represents n b) [Module.Finite ℤ (Additive M)]
    (ha : ∀ m, (X.q m).val = m / U.θ m) (d : D.anti) (t : M) (ht : P.r t = d.val) :
    (U.variedNormalizingSection X d t ha ht).Represents n (b / X.variation d t ht) := by
  constructor
  · intro w
    let k := P.source.weilLift (X.exponent d t ht) w
    change n w = U.torus (b.1 w / k) * (U.torus k * U.c w)
    erw [← mul_assoc, ← map_mul, div_mul_cancel (b.1 w) k, h.1]
  · change U.torus (minusOne t) * E.s = U.torus (b.2 / minusOne t) * L.twist
    have hs : (minusOne t)⁻¹ = minusOne t := (map_inv minusOne t).symm.trans (minusOne_inv _)
    rw [h.2, ← mul_assoc, ← map_mul U.torus (minusOne t) b.2]
    erw [div_eq_mul_inv b.2 (minusOne t), hs,
      mul_comm (minusOne t) b.2]

theorem Represents.project_varied (h : U.Represents n b) [Module.Finite ℤ (Additive M)]
    (hi : Function.Injective U.torus) (ha : ∀ m, (X.q m).val = m / U.θ m)
    (d : D.anti) (t : M) (ht : P.r t = d.val) {b' : Arrow.Y M M}
    (h' : (U.variedNormalizingSection X d t ha ht).Represents n b') :
    X.project F b' = X.project F b / F.signCycle d t ht := by
  rw [h'.unique (h.varied X ha d t ht) hi, X.project_div]

end NormalizingSection
end Langlands.Endoscopy.GeometricTransfer.RealPhase
