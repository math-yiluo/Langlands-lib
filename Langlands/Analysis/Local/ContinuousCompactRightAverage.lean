import Langlands.Representation.Unitary.CompactIsometricAverage
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Averaging continuous functions over a compact right subgroup -/

noncomputable section

open MeasureTheory Set Topology

namespace Langlands.Analysis

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (f : C(H, ℂ))

/-- Continuity of right translation is uniform in the function argument over a fixed compact set. -/
theorem exists_identityNeighborhood_norm_rightTranslate_sub_lt
    (C : Set H) (hC : IsCompact C) (ε : ℝ) (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (1 : H), ∀ x ∈ C, ∀ h ∈ V, ‖f (x * h) - f x‖ < ε := by
  let W : Set (H × H) := {p | ‖f (p.1 * p.2) - f p.1‖ < ε}
  have ho : IsOpen W := isOpen_lt
    (((f.continuous.comp (continuous_fst.mul continuous_snd)).sub
      (f.continuous.comp continuous_fst)).norm) continuous_const
  have hCW : C ×ˢ ({1} : Set H) ⊆ W := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    have he : y = 1 := Set.mem_singleton_iff.mp hy
    simpa [W, he] using hε
  obtain ⟨U, V, _, hV, hCU, h1, hUV⟩ := generalized_tube_lemma hC isCompact_singleton ho hCW
  refine ⟨V, hV.mem_nhds (h1 rfl), fun x hx h hh => ?_⟩
  show (x, h) ∈ W
  exact hUV ⟨hCU hx, hh⟩

variable (N : Subgroup H) [CompactSpace N] [MeasurableSpace N] [BorelSpace N]

local notation "dN" => compactProbabilityHaar N

/-- Probability Haar averaging of a continuous function by right translations. -/
def continuousCompactRightAverage : C(H, ℂ) :=
  ⟨fun x => ∫ n : N, f (x * (n : H)) ∂dN, by
    rw [← continuousOn_univ]
    apply continuousOn_integral_of_compact_support (s := Set.univ) (μ := dN) isCompact_univ
    · exact (f.continuous.comp
        (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))).continuousOn
    · simp⟩

@[simp] theorem continuousCompactRightAverage_apply (x : H) :
    continuousCompactRightAverage f N x = ∫ n : N, f (x * (n : H)) ∂dN := rfl

theorem continuousCompactRightAverage_right (x : H) (n : N) :
    continuousCompactRightAverage f N (x * (n : H)) = continuousCompactRightAverage f N x := by
  rw [continuousCompactRightAverage_apply, continuousCompactRightAverage_apply]
  simp_rw [mul_assoc, ← Subgroup.coe_mul]
  exact integral_mul_left_eq_self (fun k : N => f (x * (k : H))) n

theorem continuousCompactRightAverage_left (x y : H) (c : ℂ)
    (h : ∀ a : H, f (y * a) = c * f a) :
    continuousCompactRightAverage f N (y * x) = c * continuousCompactRightAverage f N x := by
  rw [continuousCompactRightAverage_apply, continuousCompactRightAverage_apply]
  simp_rw [mul_assoc, h]
  exact integral_const_mul c _

private theorem integrable_rightTranslate (x : H) : Integrable (fun n : N => f (x * (n : H))) dN :=
  (f.continuous.comp (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- When all the translating points are in a neighborhood of uniform continuity,
the average is close to the given function throughout the compact set. -/
theorem norm_continuousCompactRightAverage_sub_le {C V : Set H} {ε : ℝ}
    (hV : ∀ x ∈ C, ∀ y ∈ V, ‖f (x * y) - f x‖ ≤ ε) (hN : (N : Set H) ⊆ V)
    (x : H) (hx : x ∈ C) :
    ‖continuousCompactRightAverage f N x - f x‖ ≤ ε := by
  have hi := integrable_rightTranslate f N x
  have hi' : Integrable (fun n : N => f (x * (n : H)) - f x) dN :=
    hi.sub (integrable_const _)
  have he : continuousCompactRightAverage f N x - f x =
      ∫ n : N, (f (x * (n : H)) - f x) ∂dN := by
    rw [continuousCompactRightAverage_apply, integral_sub hi (integrable_const _)]
    simp
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    (∫ n : N, ‖f (x * (n : H)) - f x‖ ∂dN) ≤ ∫ _ : N, ε ∂dN :=
      integral_mono_ae hi'.norm (integrable_const _)
        (Filter.Eventually.of_forall fun n => hV x hx n (hN n.property))
    _ = ε := by simp

end Langlands.Analysis
