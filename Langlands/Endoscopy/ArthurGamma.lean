import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.Parity

/-! # Modified gamma factors and reflection at the origin -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.LocalFactor

/-- Arthur's modification of the gamma factor, using the original representation
at both arguments of its L-factor. -/
def arthurGamma (L ε : ℂ → ℂ) (s : ℂ) : ℂ := ε s * L (1 + s) / L s

/-- The usual gamma factor, with the L-factor of the contragredient supplied separately. -/
def ordinaryGamma (L Ldual ε : ℂ → ℂ) (s : ℂ) : ℂ := ε s * Ldual (1 - s) / L s

/-- A value obtained by extending a punctured germ holomorphically at zero. -/
def ExtendsAtZero (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = a ∧ f =ᶠ[𝓝[≠] 0] g

theorem ExtendsAtZero.unique {f : ℂ → ℂ} {a b : ℂ}
    (ha : ExtendsAtZero f a) (hb : ExtendsAtZero f b) : a = b := by
  obtain ⟨g, hg, rfl, eg⟩ := ha
  obtain ⟨h, hh, rfl, eh⟩ := hb
  exact tendsto_nhds_unique ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' eg.symm)
    ((hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' eh.symm)

theorem arthurGamma_div_ordinaryGamma (L Ldual ε : ℂ → ℂ) (s : ℂ)
    (hd : Ldual (1 - s) = L (1 - s)) (h : ordinaryGamma L Ldual ε s ≠ 0) :
    arthurGamma L ε s / ordinaryGamma L Ldual ε s = L (1 + s) / L (1 - s) := by
  unfold ordinaryGamma at h
  have hε : ε s ≠ 0 := fun he => h (by simp [he])
  have hL : L s ≠ 0 := fun he => h (by simp [he])
  simp only [arthurGamma, ordinaryGamma, hd, div_div_div_cancel_right₀ hL,
    mul_div_mul_left _ _ hε]

/-- A finite Laurent order, including a negative order, gives a removable quotient
under reflection. -/
theorem reflection {f : ℂ → ℂ} (hf : MeromorphicAt f 0) (h : meromorphicOrderAt f 0 ≠ ⊤) :
    ExtendsAtZero (fun s => f s / f (-s)) ((-1 : ℂ) ^ (meromorphicOrderAt f 0).untop₀) := by
  obtain ⟨g, hg, hg0, he⟩ := (meromorphicOrderAt_ne_top_iff hf).mp h
  let m := (meromorphicOrderAt f 0).untop₀
  have hn : AnalyticAt ℂ (fun s => g (-s)) 0 :=
    (show AnalyticAt ℂ g (-0) by simpa using hg).comp analyticAt_id.neg
  refine ⟨fun s => (-1 : ℂ) ^ m * (g s / g (-s)), analyticAt_const.mul
    (hg.div hn (by simpa using hg0)), by simp [hg0, m], ?_⟩
  have ht : Tendsto (fun s : ℂ => -s) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (show Tendsto (fun s : ℂ => s) (𝓝[≠] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).neg
    · filter_upwards [self_mem_nhdsWithin] with s hs using neg_ne_zero.mpr hs
  filter_upwards [he, ht.eventually he, self_mem_nhdsWithin] with s hs hns hs0
  change s ≠ 0 at hs0
  change f (-s) = _ at hns
  rw [hs, hns]
  simp only [sub_zero, smul_eq_mul]
  rw [show -s = (-1 : ℂ) * s by simp, mul_zpow, mul_assoc, mul_comm ((-1 : ℂ) ^ m),
    div_mul_eq_div_div, mul_div_mul_left _ _ (zpow_ne_zero m hs0)]
  simp only [div_eq_mul_inv, ← inv_zpow, inv_neg, inv_one, mul_comm]

/-- The last step of the modified gamma comparison, assuming the ordinary
gamma identity and the dual L-factor identities on a punctured neighbourhood. -/
def GammaSignStatement : Prop :=
  ∀ (L₁ L₂ D₁ D₂ ε₁ ε₂ : ℂ → ℂ),
    let f₁ := fun s => L₁ (1 + s)
    let f₂ := fun s => L₂ (1 + s)
    MeromorphicAt f₁ 0 → meromorphicOrderAt f₁ 0 ≠ ⊤ →
    MeromorphicAt f₂ 0 → meromorphicOrderAt f₂ 0 ≠ ⊤ →
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), D₁ (1 - s) = L₁ (1 - s) ∧ D₂ (1 - s) = L₂ (1 - s)) →
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), ordinaryGamma L₁ D₁ ε₁ s = ordinaryGamma L₂ D₂ ε₂ s ∧
      ordinaryGamma L₁ D₁ ε₁ s ≠ 0) →
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧
      a = (-1 : ℂ) ^ ((meromorphicOrderAt f₁ 0).untop₀ - (meromorphicOrderAt f₂ 0).untop₀) ∧
      ExtendsAtZero (fun s => arthurGamma L₁ ε₁ s / arthurGamma L₂ ε₂ s) a

end Langlands.Endoscopy.LocalFactor
