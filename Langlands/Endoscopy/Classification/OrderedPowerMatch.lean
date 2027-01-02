import Langlands.Endoscopy.Classification.OrderedPowerLevel
import Langlands.Endoscopy.Classification.OrderedOrbitLift
import Langlands.Endoscopy.Classification.OrderedChamberLists

/-! # Measured comparison for an ordered matrix chamber -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open PrincipalCuts SimultaneousTransfer
open private shifted_centralizer from Langlands.Endoscopy.Classification.LocalPrincipalFamilyProof
open scoped NNReal
attribute [local instance high] LocalGroup.conjugation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe g b

variable {G : LocalGroup.{g}}

theorem UnitCore.translate {x : Orbit G 1} (hx : UnitCore x) (a : Subgroup.center G.X) :
    UnitCore (x.translate a) := by
  constructor
  · rw [Orbit.translate_point]
    have h := hx.1
    unfold centralCore at h ⊢
    rwa [← shifted_centralizer a]
  · exact (x.translate_compact_volume a (G.identity : Set G.X)).trans hx.2

theorem ConjugateIn.symm {x y : G.X} (h : ConjugateIn G x y) : ConjugateIn G y x := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b⁻¹,?_⟩
  rw [Subgroup.coe_inv,← hb, inv_inv, mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left]

namespace Cut.PowerData
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} {C : Cut L H}
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (R : C.PowerData F)

/-- Point and numerical conditions for a comparison, in the normalizations
of the two original representatives. -/
structure Match (k : ℕ) (x : Orbit C.leviGroup 1) (y : Orbit (L.acted H) 1) : Prop where
  lower : UnitCore x
  upper : UnitCore y
  component : H = L.identity ∨ (L.identity.toSubgroup.index = 2 ∧
    R.central.val ∈ C.leviGroup.identity ∧ x.point.val.val ∉ L.identity)
  member : R.central.val ^ k * x.point ∈ R.chamber k
  conjugate : ConjugateIn (L.acted H) (R.central.val ^ k * x.point).val y.point
  ratio : (y.discriminant : ℂ) * C.chart.root (R.central.val ^ k * x.point) = x.discriminant

variable {R} {k : ℕ} {x : Orbit C.leviGroup 1} {y : Orbit (L.acted H) 1}

private theorem component_pow (h : R.Match k x y) : H = L.identity ∨
    (L.identity.toSubgroup.index = 2 ∧ (R.central.val ^ k * x.point).val.val ∉ L.identity) := by
  rcases h.component with hH | ⟨hi,hb,hx⟩
  · exact Or.inl hH
  refine Or.inr ⟨hi, fun hm => hx ?_⟩
  have hs : R.central.val.val.val ∈ L.identity := hb
  simp only [Subgroup.coe_mul,Subgroup.coe_pow] at hm
  exact (L.identity.mul_mem_cancel_left (L.identity.pow_mem hs k)).mp hm

theorem Match.inChamber (h : R.Match k x y) (hl : OrbitLiftStatement.{g}) :
    C.descent.InChamber (R.chamber k) (R.central ^ k) y x := by
  let u := x.translate (R.central ^ k)
  have hp : u.point = R.central.val ^ k * x.point := x.translate_point _
  have hm : u.point ∈ R.chamber k := hp.symm ▸ h.member
  have hc : ConjugateIn (L.acted H) u.point.val y.point := hp.symm ▸ h.conjugate
  have hcomp : H = L.identity ∨ (L.identity.toSubgroup.index = 2 ∧ u.point.val.val ∉ L.identity) :=
    hp.symm ▸ component_pow h
  have hz : C.CentralizerTest u.point := fun b _ hb => R.transporter hm hm b hb
  have hd : (y.discriminant : ℂ) = (u.discriminant : ℂ) * C.chart.root u.point *
      (((C.chart.root u.point ^ 2)⁻¹ : ℝ≥0) : ℂ) := by
    rw [show u.discriminant = x.discriminant from x.translate_discriminant _, hp, ← h.ratio]
    have hr := (Descent.chamber C.descent).1 _ ((R.descent k).1 _ h.member) _
      (R.jacobian h.member).2
    have hr' : (C.chart.root (R.central.val ^ k * x.point) : ℂ) ^ 2 *
        (((C.chart.root (R.central.val ^ k * x.point) ^ 2)⁻¹ : ℝ≥0) : ℂ) = 1 := by
      exact_mod_cast hr
    rw [mul_assoc (y.discriminant : ℂ), ← sq, mul_assoc, hr', mul_one]
  obtain ⟨Y,he,hY,hdY,_⟩ := hl.2 C u y (h.lower.translate _) h.upper hcomp hz hc _
    (R.jacobian hm).2 hd
  have heq : Y.point = u.point.val := he.1.trans (C.embedding _)
  have hcon : ConjugateIn (L.acted H) y.point Y.point := heq.symm ▸ hc.symm
  exact ⟨Y,u,(hl.1 y Y h.upper hY hdY.symm hcon).1,x.shift_translate _,he,hm⟩

end Cut.PowerData
end Langlands.Endoscopy.Classification.LocalGroup
