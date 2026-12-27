import Langlands.Endoscopy.GeometricTransfer.KLogPairing

/-! # Comparison of real pairings on cocharacters evaluated at minus one -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation
open Langlands.Weil.Archimedean Principal SimultaneousTransfer LocalDuality Weighted TwistedConjugacy StableOrbit RealCycles
local notation "Γ" => GaloisSide ℝ
local notation "ω" => RealWeil.j
variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup B] [CommGroup M]
  {D : Coordinates conjugation A B} {P : Presentation D M}
  {x : P.CocyclesInput} {z : (RealWeil → P.r.ker) × M}

theorem relation_odd (hz : P.dual.IsCycle z) :
    (z.1 ω).val = z.2⁻¹ * (P.source.τ z.2)⁻¹ ∧ P.relations.τ (z.1 ω) = z.1 ω := by
  have h := hz.2.2 ω
  change (z.1 ω).val = z.2⁻¹ * P.source.twist ω z.2 at h
  rw [Characters.twist_apply] at h
  refine ⟨h, Subtype.ext ?_⟩
  change P.r.ker.subtype (P.relations.τ (z.1 ω)) = (z.1 ω).val
  rw [P.relation_eq]
  change P.source.τ (z.1 ω).val = _
  rw [h, map_mul, map_inv, map_inv, P.source.involutive, mul_comm]

namespace Logs
variable (s : P.Logs x)

theorem twice (hz : P.dual.IsCycle z) :
    2 * (s.f z.2 / s.g (z.1 ω)).toAdd =
      (((s.l z.2).toAdd - (s.t (z.1 ω)).toAdd : ℤ) : ℝ) := by
  obtain ⟨h, ht⟩ := relation_odd hz
  rw [Int.cast_sub, ← integral_apply, ← integral_apply, s.hl, s.ht, h, ht,
    map_mul s.f, map_inv s.f, map_inv s.f]
  simp only [toAdd_div, toAdd_mul, toAdd_inv]
  ring

theorem eval_half (hz : P.dual.IsCycle z) :
    s.eval (P.halfMap.push z) = P.evaluations.value x z := by
  have e := period_half (s.twice hz)
  rw [map_div, map_div, s.hf, s.hg, zpow_sub, div_eq_mul_inv, ← inv_zpow, inv_neg, inv_one] at e
  exact e.symm

end Logs

variable (P) [Module.Free ℤ (Additive M)] [Module.Free ℤ (Additive P.r.ker)]

theorem pair_half (hx : P.geometric.IsCycle x) (hz : P.dual.IsCycle z) :
    P.logPairing.pair x (P.halfMap.push z) = P.evaluations.pairing.pair x z := by
  obtain ⟨s⟩ := logs_nonempty hx
  exact (P.logValue_eq s hx (P.halfMap.cycle hz)).trans (s.eval_half hz)

variable (b : D.anti) (m : M) (hm : P.r m = b.val)

/-- Variation by the image of a character lift in the complex dual tori. -/
def weilVariation (hm : P.r m = b.val) : Variation A :=
  ⟨⟨_, _, _, _, P.geometric, P.weilDual, P.logPairing⟩, P.inclusion,
    P.halfMap.push (P.lift b m hm), P.halfMap.cycle (P.cycle b m hm)⟩

theorem weil_character : (P.weilVariation b m hm).character = D.character b := by
  rw [← P.character b m hm]
  apply MonoidHom.ext
  intro c
  obtain ⟨a, ha, he⟩ := c.property
  rw [show c = lcClass a ha from Subtype.ext he.symm]
  change P.inclusion.character P.logPairing (P.halfMap.cycle (P.cycle b m hm)) (lcClass a ha) =
    P.inclusion.character P.evaluations.pairing (P.cycle b m hm) (lcClass a ha)
  rw [P.inclusion.character_class, P.inclusion.character_class]
  exact P.pair_half (P.inclusion.cycle a ha) (P.cycle b m hm)

end Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation
