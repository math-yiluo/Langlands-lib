import Langlands.Stabilization.Local.StableComparison

/-! # Proof of the stability of stable compact theta and stable compact weighted integrals,
MW VIII.4.2 -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm CompactSystem
  HarmonicAnalysis GMFamily Spectral Chamber Schwartz

/-- MW VIII.4.2: at a node `G`, stable compact theta and every stable compact weighted
integral at a distribution of `Δ` vanish on the kernel of `S.proj G`. -/
theorem stableComparison : StableComparisonStatement := by
  intro hLink hSL hSS hVS hSV hCC hRC ι A B W _ _ S M _ _ _ _ _ _ Ht _ DH κ O U _ _ pst θc
    D cI Δ δ L _ _ _ _ Y _ _ P θ K X _ _ _ supp E _ _ _ a Λ σ _ _ Rep tr Dc Lev C _ _ cst
    hdata hδ hcI hfin hΛ hbase hreg hXI G j hbot heval hdeep hhigh hcusp
  -- The link reduces each stable compact weighted integral at `G` to the bottom Levi.
  have hlink : ∀ f, S.proj G f = 0 → ∀ δ' ∈ Δ,
      S.stableIntegral (fun G' => cI G' δ') G f = P δ' G ⊥ (j (S.stableTheta pst θc G f)) := by
    intro f hf δ' hδ'
    rw [((hSL hLink S cI δ' (P δ') θ (hdata δ' hδ')).2 G f (hhigh f hf)), hbot]
    rfl
  have key : ∀ f, S.proj G f = 0 → S.stableTheta pst θc G f = 0 := by
    intro f hf
    -- Compactness: the orbital values of the stable compact theta vanish off finitely
    -- many heights, so it is a compact class.
    obtain ⟨Ω, hΩ, hvan⟩ := (hSS S K supp (fun i G' => cI G' (δ i)) hcI G).1 f
    obtain ⟨T, hT⟩ := hfin Ω hΩ
    have hev : ∀ i, O.ht i ∉ T → O.almost.eval i (S.stableTheta pst θc G f) = 0 := by
      intro i hi
      rw [← heval i, ← hlink f hf (δ i) (hδ i)]
      exact hvan i (hT i hi)
    obtain ⟨y, hy⟩ := ((hCC O).2 (S.stableTheta pst θc G f)).2 ⟨T, hev⟩
    -- Spectral step: the regular functions have vanishing chamber sums, hence vanish.
    have hzero : ∀ ρ, tr ρ (O.ofCompact y) (point Λ 0) = 0 := by
      intro ρ
      have hr : tr ρ (O.ofCompact y) ∈ regular Λ := hreg ρ y
      obtain ⟨-, -, hexp, hchamber⟩ := hRC hΛ σ _ hr
      have hV := (hSV hVS S hΛ σ (Dc ρ) (tr ρ) _ (hbase ρ) G f).2
      obtain ⟨w, ν, hd⟩ := hdeep ρ f
      have h0 : shifted σ 0 (tr ρ (O.ofCompact y)) = 0 := by
        rw [← hchamber ((Dc ρ).weight G) ((Dc ρ).partition G) ν, hy]
        exact hV w ν hd
      rw [hexp, h0]
      simp
    rw [← hy]
    exact hXI y (fun R => hy ▸ hcusp f hf R) hzero
  refine ⟨fun f hf => LinearMap.mem_ker.mpr (key f (LinearMap.mem_ker.mp hf)),
    fun δ' hδ' f hf => LinearMap.mem_ker.mpr ?_⟩
  have h := hlink f (LinearMap.mem_ker.mp hf) δ' hδ'
  rw [key f (LinearMap.mem_ker.mp hf), map_zero, map_zero] at h
  exact h

end Langlands.Stabilization.Local.StableSystem
