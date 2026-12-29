import Langlands.Endoscopy.Tempered.IncidentChoiceStatement

/-! # Determining the unique incident term from the slice identities -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Filter QuotientIntegration ActionOrbital

namespace IncidentChoice
variable {F : Type*} [Field F] [TopologicalSpace F] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} {Y : Type} [TopologicalSpace Y] [MulAction G Y]

private theorem meets (T : OrbitTerm μ Y) {U : Set Y} (hu : IsClopen U) (hc : IsCompact U)
    (h : T.integral (Hecke.TestFunction.characteristic hu hc) ≠ 0) : ∃ g : G, g⁻¹ • T.x ∈ U := by
  by_contra! hm
  let := T.space
  let φ := Hecke.TestFunction.characteristic hu hc
  have he : orbitFunction G T.x φ = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | _ a =>
      change φ (a⁻¹ • T.x) = 0
      rw [Hecke.TestFunction.characteristic_apply, Set.indicator_of_notMem (hm a)]
  apply h
  change orbitalIntegral G T.x T.ν φ = 0
  rw [orbitalIntegral, he, Pi.zero_def, integral_zero]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem reaches [AddCommGroup Y] [Module F Y] [ContinuousSMul F Y]
    [ContinuousSMul G Y] [SMulCommClass G F Y] (x X : Y) (t : Fˣ)
    (hfix : ∃ g : G, t • (g • x) = x)
    (hinc : x ∈ closure (Set.range (fun p : ℕ × G => t ^ p.1 • (p.2⁻¹ • X))))
    {U : Set Y} (hu : IsOpen U) (g : G) (hg : g⁻¹ • x ∈ U) (m : ℕ) :
    ∃ n ≥ m, ∃ a : G, t ^ n • (a⁻¹ • X) ∈ U := by
  have hc (a : G) (c : Fˣ) (y : Y) : a • (c • y) = c • (a • y) := by
    rw [Units.smul_def, Units.smul_def, smul_comm]
  obtain ⟨b, hb⟩ := hfix
  have hf (n : ℕ) : t ^ n • (b ^ n • x) = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, mul_smul, mul_smul, ← hc, hb, ih]
  let f := fun y : Y => t ^ m • ((g⁻¹ * b ^ m) • y)
  have hcont : Continuous f := by
    unfold f
    simp only [Units.smul_def]
    exact continuous_const.smul (continuous_const.smul continuous_id)
  have hx : x ∈ f ⁻¹' U := by
    change t ^ m • ((g⁻¹ * b ^ m) • x) ∈ U
    rwa [mul_smul, ← hc, hf]
  obtain ⟨_, hy, ⟨n, a⟩, rfl⟩ := mem_closure_iff.mp hinc _ (hu.preimage hcont) hx
  refine ⟨m + n, Nat.le_add_right _ _, (g⁻¹ * b ^ m * a⁻¹)⁻¹, ?_⟩
  change t ^ m • ((g⁻¹ * b ^ m) • (t ^ n • (a⁻¹ • X))) ∈ U at hy
  rwa [inv_inv, pow_add, mul_smul, mul_smul (g⁻¹ * b ^ m), ← hc]
end IncidentChoice

set_option maxHeartbeats 800000 in
theorem incidentChoice : IncidentChoiceStatement := by
  classical
  intro F _ _ _ _ G _ _ _ _ _ μ Y _ _ _ _ _ _ _ I O A D N s u x X incident hD hfix hall
  have exists_incident (r : O) : ∃ j, incident r j := by
    by_contra! h
    have hzero := hall (fun _ => 0) (fun l => if l = r then 1 else 0) (by
      intro l j hj
      rw [ite_eq_right (show l ≠ r from fun he => h j (he ▸ hj)), zero_mul])
    obtain ⟨U, ho, hk, j, c, m, hm, _, _, hc, he⟩ := hzero r
    change (0 : ℂ) = (if r = r then 1 else 0) * c at hc
    rw [ite_eq_left rfl, one_mul] at hc
    obtain ⟨n, hn, _⟩ := he.exists
    rw [← hc, zero_mul, zero_mul] at hn
    exact hm hn.symm
  have hnormal := hall u (fun _ => 1) (by intros; rw [one_mul])
  have unique (r : O) : ∃ j, (∀ l, incident r l ↔ l = j) ∧ u j ≠ 0 := by
    obtain ⟨U, ho, hk, j, c, m, hm, hreg, _, hw, he⟩ := hnormal r
    have hhit : (N r).integral (Hecke.TestFunction.characteristic ho hk) ≠ 0 := by
      rwa [← hD, hreg]
    obtain ⟨g, hg⟩ := IncidentChoice.meets (N r) ho hk hhit
    obtain ⟨n, hn⟩ := eventually_atTop.mp he
    have heq (l) (hl : incident r l) : l = j := by
      obtain ⟨p, hp, a, ha⟩ := IncidentChoice.reaches (x r) (X l) (s ^ 2) (hfix r) hl
        ho.isOpen g hg n
      exact by_contra fun h => (hn p hp).2 l h a ha
    obtain ⟨l, hl⟩ := exists_incident r
    refine ⟨j, fun q => ⟨heq q, fun e => by rwa [e, ← heq l hl]⟩, ?_⟩
    change u j = 1 * c at hw
    rw [one_mul] at hw
    intro hz
    have hvol := (hn n le_rfl).1
    rw [← hw, hz, zero_mul, zero_mul] at hvol
    exact hm hvol.symm
  choose J hj hne using unique
  refine ⟨J, hj, hne, fun w => hall _ _ ?_, ?_⟩
  · intro r j h
    rw [(hj r j).mp h, div_mul_cancel₀ _ (hne r)]
  · rintro r w ⟨j, h, hw⟩
    rw [(hj r j).mp h] at hw
    rw [hw, div_self (hne r)]

end Langlands.Endoscopy.Tempered
