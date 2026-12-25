import Langlands.Endoscopy.Generic.TwistedTranslation
import Langlands.Endoscopy.Tempered.ConicSeparationProof
import Langlands.Endoscopy.Tempered.MixedChartProof

/-! # Detecting the phase in twisted coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped _root_.Topology
open Filter HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered

universe g u
namespace TwistedTranslation

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] {β : LinearMap.BilinForm F Y}
    (hs : β.IsSymm) (hn : β.Nondegenerate)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F Y]
  [IsModuleTopology F Y] [IsTopologicalAddGroup Y] [BorelSpace Y]
  [TopologicalSpace Y] [MeasurableSpace Y] in
private theorem scaled (c : Fˣ) (z x : Y) :
    pairingCharacter ψ β (c • z) x = pairingCharacter ψ β z (c • x) := by
  simp only [pairingCharacter, Units.smul_def, LinearMap.map_smul, LinearMap.smul_apply]

omit [IsTopologicalAddGroup Y] [BorelSpace Y] [MeasurableSpace Y] in
include hs hn in
private theorem phase (L : AddSubgroup Y) (a t : Fˣ) (x : Y)
    (hL : ∀ z ∈ L, t • z ∈ L)
    (d : ℂ) (φ : Y → ℂ)
    (hφ : ∀ y : Y, φ y =
      (L : Set Y).indicator (fun v => pairingCharacter ψ β v x * d) (a⁻¹ • y))
    (z u : Y) (hz : z ∈ L) (hu : u ∈ L) (hx : pairingCharacter ψ β u (t • x) = 1)
    (y : Y) :
    φ (y + (a * t) • z + (a * t) • u) = pairingCharacter ψ β z (t • x) * φ y := by
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  rw [hφ, hφ, smul_add, smul_add, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
  have hm : a⁻¹ • y + t • z + t • u ∈ (L : Set Y) ↔ a⁻¹ • y ∈ (L : Set Y) :=
    (L.add_mem_cancel_right (hL u hu)).trans (L.add_mem_cancel_right (hL z hz))
  by_cases h : a⁻¹ • y ∈ (L : Set Y)
  · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h, hB.map_add_left,
      hB.map_add_left, scaled ψ t z, scaled ψ t u, hx, mul_one, mul_comm _ (pairingCharacter ψ β z _),
      mul_assoc]
  · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h, mul_zero]

end TwistedTranslation

open TwistedTranslation in
/-- For large `n`, a test given in the chart `q` by an annihilator and a phase is
multiplied by a scalar different from one under right translation by `g * e w * g⁻¹`,
for every `g` and some `w ∈ W`. -/
theorem twistedTranslationTest : TwistedTranslationStatement.{g,u} := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ Z _ _ χ p q e a
    hχ hχg hβ he heq hp ha C hc hdis M W hmo hmc hwo hwc hw L
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  have hlo : IsOpen (L : Set Y) := hB.isOpen_annihilator hmc
  have hlc : IsCompact (L : Set Y) := hB.isCompact_annihilator_compactOpen M hmo hmc
  obtain ⟨K, hk, V, hv, hsep⟩ :=
    conicSeparation ψ hs hn dY χ p hχ hχg hβ hp C hc hdis M W hmo hmc hwo hwc
  let U := (L : Set Y) ∩ (hB.annihilator K : Set Y)
  have hu : U ∈ 𝓝 (0 : Y) := inter_mem (hlo.mem_nhds L.zero_mem)
    ((hB.isOpen_annihilator hk).mem_nhds (hB.annihilator K).zero_mem)
  obtain ⟨D, hd, B, hb, hmix⟩ := he.2.2.2.2 _ hlc U hu
  have hsrc : q.source ∩ q ⁻¹' D ∈ 𝓝 (0 : Y) := by
    refine inter_mem (q.open_source.mem_nhds he.1) ((q.continuousAt he.1).preimage_mem_nhds ?_)
    rwa [he.2.1]
  have hsml : ∀ᶠ n in atTop, ∀ m : ℕ, ((a n * p ^ m : Fˣ) : F) ∈ V ∩ B := by
    filter_upwards [ha.eventually (MixedChart.shrink hp.isCompact_insert_range
      (inter_mem hv hb))] with n hsmall m
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact hsmall _ (Set.mem_insert_of_mem _ (Set.mem_range_self m))
  filter_upwards [hsml, ha.eventually (MixedChart.shrink hlc hsrc)] with n hsmall hnear
  intro h x hx
  obtain ⟨m, hkx, hstable, hdir⟩ := hsep h x hx
  intro b d hbt hbq g
  let φ := fun y : Y => (L : Set Y).indicator (fun v => pairingCharacter ψ β v x * d) ((a n)⁻¹ • y)
  have hval (j : G) (hj : j ∈ q.target) : b j = φ (q.symm j) := by
    simpa only [q.right_inv hj] using hbq _ (q.map_target hj)
  have hout (j : G) (hj : j ∉ D) : b j = 0 := by
    by_contra h
    have ht := hbt h
    have hmem : (a n)⁻¹ • q.symm j ∈ (L : Set Y) := by
      by_contra hnot
      exact h ((hval j ht).trans (Set.indicator_of_notMem hnot _))
    have hh : a n • ((a n)⁻¹ • q.symm j) ∈ q.source ∩ q ⁻¹' D := hnear _ hmem
    rw [smul_inv_smul] at hh
    apply hj
    simpa only [Set.mem_preimage, q.right_inv ht] using hh.2
  let s := a n * p ^ m
  obtain ⟨z, hz, hwz, hr⟩ := hdir _ (hsmall m).1 g
  obtain ⟨hsz, hstep⟩ := hmix s (hsmall m).2 z hz
  let w := g⁻¹ • (s • z)
  have hgw : g • w = s • z := smul_inv_smul _ _
  have hew : g * e w * g⁻¹ = e (s • z) := by
    rw [← heq g w (hw hwz) (hgw.symm ▸ hsz), hgw]
  refine ⟨w, hwz, _, hr, ?_⟩
  intro j
  rw [hew]
  by_cases hj : j ∈ D ∨ j * e (s • z) ∈ D
  · obtain ⟨hj0, hj1, u, hU, herr⟩ := hstep j hj
    have hux : pairingCharacter ψ β u (p ^ m • x) = 1 :=
      (hB.symm _ _).trans ((hB.mem_annihilator.mp hU.2) _ hkx)
    rw [hval _ hj1, hval _ hj0, herr]
    exact phase ψ hs hn L (a n) (p ^ m) x hstable d φ (fun _ => rfl) z u hz hU.1 hux _
  · rw [hout _ (not_or.mp hj).2, hout _ (not_or.mp hj).1, mul_zero]

end Langlands.Endoscopy.Generic
