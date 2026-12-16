import Langlands.Analysis.HeightShiftCharacters

/-! # Separating limits by height translations -/
noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false
namespace Langlands.Analysis
variable {α ι : Type*} {b : ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- Convergence of a varying finite exponential sum for every height test. -/
def HasHeightShiftLimits (L : Filter α) (S : Finset ι) (s : ι → α → Z) (c : ι → α → ℂ) : Prop :=
  ∀ y : Y, ∃ a : ℂ, Tendsto (fun z => ∑ j ∈ S, c j z * heightShiftCharacter y (s j z)) L (𝓝 a)

variable {L : Filter α} {S : Finset ι} {s : ι → α → Fin b → ℂ} {c : ι → α → ℂ}
    {t : ι → Fin b → ℂ}

private theorem tendsto_heightShiftCharacter (y : Y) {f : α → Z} {a : Z}
    (h : Tendsto f L (𝓝 a)) :
    Tendsto (fun z => heightShiftCharacter y (f z)) L (𝓝 (heightShiftCharacter y a)) := by
  have hc : Continuous (heightShiftCharacter y) := by unfold heightShiftCharacter; fun_prop
  exact (hc.tendsto a).comp h

private theorem HasHeightShiftLimits.erase [DecidableEq ι]
    (h : HasHeightShiftLimits L S s c) {k : ι} (hk : k ∈ S) (y : Y) {a : Z}
    (hs : Tendsto (s k) L (𝓝 a)) :
    HasHeightShiftLimits L (S.erase k) s (fun j z => c j z *
      (heightShiftCharacter y (s j z) - heightShiftCharacter y (s k z))) := by
  intro v
  obtain ⟨A, hA⟩ := h (y + v)
  obtain ⟨B, hB⟩ := h v
  refine ⟨_, (hA.sub ((tendsto_heightShiftCharacter y hs).mul hB)).congr' ?_⟩
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hk]
  simp only [heightShiftCharacter_add, Pi.mul_apply]
  rw [show c k z * (heightShiftCharacter y (s k z) * heightShiftCharacter v (s k z)) -
      heightShiftCharacter y (s k z) * (c k z * heightShiftCharacter v (s k z)) = 0 by ring, zero_add]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- At a limiting exponent distinct from all the others, the coefficient has a
limit. No estimate or limit is assumed for the separate coefficients. -/
theorem HasHeightShiftLimits.coefficient (h : HasHeightShiftLimits L S s c)
    (hs : ∀ j ∈ S, Tendsto (s j) L (𝓝 (t j))) {i : ι} (hi : i ∈ S)
    (hi' : ∀ j ∈ S, j ≠ i → t i ≠ t j) : ∃ a : ℂ, Tendsto (c i) L (𝓝 a) := by
  classical
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    by_cases he : ∃ k ∈ S, k ≠ i
    · obtain ⟨k, hk, hki⟩ := he
      obtain ⟨y, hy⟩ := heightShiftCharacter_separates (hi' k hk hki)
      obtain ⟨A, hA⟩ := ih _ (Finset.erase_ssubset hk) (h.erase hk y (hs k hk))
        (fun j hj => hs j (Finset.mem_of_mem_erase hj)) (Finset.mem_erase.mpr ⟨hki.symm, hi⟩)
        (fun j hj => hi' j (Finset.mem_of_mem_erase hj))
      have hd := (tendsto_heightShiftCharacter y (hs i hi)).sub
        (tendsto_heightShiftCharacter y (hs k hk))
      refine ⟨_, (hA.div hd (sub_ne_zero.mpr hy)).congr' ?_⟩
      filter_upwards [hd.eventually (eventually_ne_nhds (sub_ne_zero.mpr hy))] with z hz
      exact mul_div_cancel_right₀ _ hz
    · have hS : S = {i} := by
        ext k
        rw [Finset.mem_singleton]
        exact ⟨fun hk => Classical.byContradiction fun hki => he ⟨k, hk, hki⟩, fun hki => hki.symm ▸ hi⟩
      obtain ⟨a, ha⟩ := h 0
      exact ⟨a, by simpa [hS, heightShiftCharacter] using ha⟩

end Langlands.Analysis
