import Langlands.Endoscopy.GeometricTransfer.KRealSigns
import Langlands.Endoscopy.Weighted.TorusPairingCharacter
import Langlands.Endoscopy.SimultaneousTransfer.Bifactor
import Langlands.Endoscopy.Transfer.Conventions
import Langlands.Weil.Archimedean

/-! # Changing the dual cycle of a real relative transfer factor -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Endoscopy.GeometricTransfer.RealCycles
open Langlands.Weil.Archimedean Principal LocalDuality Weighted TwistedConjugacy StableOrbit
open SimultaneousTransfer Transfer

local notation "Γ" => GaloisSide ℝ

/-- The two complexes and their pairing at a pair of related pairs. -/
structure Complexes where
  U : Type
  S : Type
  Sd : Type
  Ud : Type
  [gu : CommGroup U]
  [gs : CommGroup S]
  [gsd : CommGroup Sd]
  [gud : CommGroup Ud]
  X : TorusComplex Γ U S
  Y : TorusComplex RealWeil Sd Ud
  pairing : TorusComplex.Pairing X Y

attribute [instance] Complexes.gu Complexes.gs Complexes.gsd Complexes.gud

/-- A dual cycle and a Galois cycle for the joint I and III term. -/
structure Term extends Complexes where
  geometric : (Γ → U) × S
  dual : (RealWeil → Sd) × Ud
  geometric_cycle : X.IsCycle geometric
  dual_cycle : Y.IsCycle dual

def Term.value (r : Term) : ℂˣ := r.pairing.pair r.geometric r.dual

/-- A dual cycle to vary the row, together with the inclusion of the coefficients
of the transporter cocycle into the kernel of the Galois complex differential. -/
structure Variation (A : Type) [CommGroup A] [MulDistribMulAction Γ A] extends Complexes where
  j : KernelTorusMap A X
  z : (RealWeil → Sd) × Ud
  cycle : Y.IsCycle z

variable {A : Type} [CommGroup A] [MulDistribMulAction Γ A]

namespace Variation
variable (D : Variation A)

def character : LocallyConstantH1 Γ A →* ℂˣ := D.j.character D.pairing D.cycle

/-- The two projections take the new Galois cycle to the old one and the
transporter respectively. The dual equation uses the adjoint maps. -/
def Relates (r b : Term) (c : Cocycle Γ A) : Prop :=
  ∃ (p : r.X.Map b.X) (i : b.Y.Map r.Y) (q : r.X.Map D.X) (k : D.Y.Map r.Y),
    TorusComplex.Natural p i r.pairing b.pairing ∧ TorusComplex.Natural q k r.pairing D.pairing ∧
    (∃ u, p.push r.geometric = b.geometric * b.X.boundary u) ∧
    (∃ v, q.push r.geometric = D.j.push c * D.X.boundary v) ∧
    r.Y.IsCycle (r.dual * k.push D.z) ∧
    ∃ w, r.dual * k.push D.z = i.push b.dual * r.Y.boundary w

variable {D} {r b : Term} {c : Cocycle Γ A}

theorem Relates.value (h : D.Relates r b c) (hc : IsLocallyConstant c.val) :
    r.value * D.character (lcClass c hc) = b.value := by
  obtain ⟨p, i, q, k, hi, hk, ⟨u, hu⟩, ⟨v, hv⟩, hm, w, hw⟩ := h
  have hb := hi r.geometric b.dual r.geometric_cycle b.dual_cycle
  rw [hu, b.pairing.change_left _ _ _ b.geometric_cycle b.dual_cycle
    (hu ▸ p.cycle r.geometric_cycle)] at hb
  have hz := hk r.geometric D.z r.geometric_cycle D.cycle
  rw [hv, D.pairing.change_left _ _ _ (D.j.cycle c hc) D.cycle (hv ▸ q.cycle r.geometric_cycle),
    ← D.j.character_class D.pairing D.cycle c hc] at hz
  have ht := r.pairing.mul_right _ _ _ r.geometric_cycle r.dual_cycle (k.cycle D.cycle) hm
  rw [hw, r.pairing.change_right _ _ _ r.geometric_cycle (i.cycle b.dual_cycle) (hw ▸ hm),
    hb, hz] at ht
  exact ht.symm

end Variation

/-- Relative terms measured from a reference column `o`. -/
structure Relative (I : Type) where
  roots : I → RootProduct ℝ
  term : I → Term

namespace Relative
variable {I : Type} (r : Relative I) (o : I)

def rootRatio (i : I) : ℂˣ := (r.roots i).deltaII / (r.roots o).deltaII

def factor (i : I) : ℂˣ := r.rootRatio o i * (r.term i).value⁻¹

/-- Realization of the two parts of the relative factor by the corrected terms. -/
def Realizes (B : FactorTerms I) : Prop :=
  (∀ i, B.II i / B.II o = r.rootRatio o i) ∧
  ∀ i, (B.newI i * B.III i) / (B.newI o * B.III o) = (r.term i).value

variable {r o} {B : FactorTerms I}

theorem Realizes.prime (h : r.Realizes o B) (i : I) :
    B.prime i / B.prime o = r.factor o i := by
  rw [factor, ← h.1, ← h.2]
  unfold FactorTerms.prime
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ac_rfl

theorem Realizes.renormalized (h : r.Realizes o B) (i : I) :
    B.renormalized i / B.renormalized o = (r.factor o i)⁻¹ := by
  have inv (x : I) : B.renormalized x = (B.prime x)⁻¹ := by
    rw [FactorTerms.renormalized, FactorTerms.prime, mul_inv _ (B.II x), inv_inv]
    ac_rfl
  rw [← h.prime, inv, inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]

/-- Orient the factor in the classical (`false`) or reciprocal (`true`) convention. -/
def orient (reciprocal : Bool) (x : ℂˣ) : ℂˣ := if reciprocal then x⁻¹ else x

theorem factor_change {D : Variation A} {b : Relative I} (i : I) {c : Cocycle Γ A}
    (hc : IsLocallyConstant c.val) (hr : r.rootRatio o i = b.rootRatio o i)
    (h : D.Relates (r.term i) (b.term i) c) (s : Bool) :
    orient s (r.factor o i) = D.character (lcClass c hc) * orient s (b.factor o i) := by
  have ht : r.factor o i = D.character (lcClass c hc) * b.factor o i := by
    rw [factor, factor, hr, ← h.value hc, mul_inv]
    rw [mul_left_comm (D.character _) (b.rootRatio o i),
      mul_left_comm (D.character _) (r.term i).value⁻¹, mul_inv_cancel, mul_one]
  have hi : (D.character (lcClass c hc))⁻¹ = D.character (lcClass c hc) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, KFrame.real_h1, map_one]
  cases s
  · exact ht
  · change (r.factor o i)⁻¹ = _ * (b.factor o i)⁻¹
    rw [ht, mul_inv, hi]

end Relative
end Langlands.Endoscopy.GeometricTransfer.RealCycles
