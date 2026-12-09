import Langlands.Analysis.CompactParameterSmoothness
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Differentiating translations in the supremum norm

Continuous pointwise derivatives along a one-parameter subgroup give
derivatives in the space of continuous functions on the compact group.
In particular, at the identity the derivative of translation along a
finite ordered product of curves is the sum of those along the factors.
-/

set_option autoImplicit false

namespace Langlands.Analysis

open Filter Function
open scoped Topology

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V]

/-- Pull a continuous function back along right multiplication. -/
def compactRightTranslate (g : K) (u : C(K, V)) : C(K, V) :=
  u.comp ⟨fun x => x * g, continuous_id.mul continuous_const⟩

@[simp] theorem compactRightTranslate_apply (g x : K) (u : C(K, V)) :
    compactRightTranslate g u x = u (x * g) := rfl

@[simp] theorem compactRightTranslate_one (u : C(K, V)) : compactRightTranslate 1 u = u := by
  ext x
  simp

/-- Pull a continuous function back along left multiplication. -/
def compactLeftTranslate (g : K) (u : C(K, V)) : C(K, V) :=
  u.comp ⟨fun x => g * x, continuous_const.mul continuous_id⟩

@[simp] theorem compactLeftTranslate_apply (g x : K) (u : C(K, V)) :
    compactLeftTranslate g u x = u (g * x) := rfl

@[simp] theorem compactLeftTranslate_one (u : C(K, V)) : compactLeftTranslate 1 u = u := by
  ext x
  simp

variable [CompactSpace K]

/-- Right translation is jointly continuous for the supremum topology. -/
theorem continuous_compactRightTranslate :
    Continuous (fun p : K × C(K, V) => compactRightTranslate p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (K × C(K, V)) × K => p.1.2 (p.2 * p.1.1))
  exact continuous_eval.comp
    ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_fst.comp continuous_fst)))

/-- Left translation is jointly continuous for the supremum topology. -/
theorem continuous_compactLeftTranslate :
    Continuous (fun p : K × C(K, V) => compactLeftTranslate p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (K × C(K, V)) × K => p.1.2 (p.1.1 * p.2))
  exact continuous_eval.comp
    ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).mul continuous_snd))

variable [NormedSpace ℝ V]

omit [Group K] [IsTopologicalGroup K] in
/-- Jointly continuous pointwise one-variable derivatives differentiate the
curve of continuous functions in the supremum norm. -/
theorem hasDerivAt_of_compactPointwise {F D : ℝ → C(K, V)} (hD : Continuous D)
    (hF : ∀ t x, HasDerivAt (fun s => F s x) (D t x) t) (t : ℝ) :
    HasDerivAt F (D t) t := by
  let A : C(V, ℝ →L[ℝ] V) :=
    ⟨ContinuousLinearMap.toSpanSingleton ℝ,
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := V)).continuous⟩
  let D' (t : ℝ) : C(K, ℝ →L[ℝ] V) := A.comp (D t)
  have hD' : Continuous D' :=
    (ContinuousMap.continuous_postcomp A).comp hD
  have h := hasFDerivAt_compactFamily isOpen_univ (Set.mem_univ t) hD'.continuousOn
    (fun s _ x => (hF s x).hasFDerivAt)
  apply h.hasDerivAt.congr_deriv
  ext x
  change (1 : ℝ) • (D t) x = (D t) x
  exact one_smul ℝ _

/-- Continuous pointwise infinitesimal right translation differentiates
right translation in the supremum norm. -/
theorem hasDerivAt_compactRightTranslate
    (γ : Multiplicative ℝ →* K) (hγ : Continuous γ) (u du : C(K, V))
    (hu : ∀ x, HasDerivAt (fun t : ℝ => u (x * γ (Multiplicative.ofAdd t))) (du x) 0) :
    HasDerivAt (fun t : ℝ => compactRightTranslate (γ (Multiplicative.ofAdd t)) u) du 0 := by
  have hc : Continuous (fun t : ℝ => compactRightTranslate (γ (Multiplicative.ofAdd t)) du) :=
    continuous_compactRightTranslate.comp ((hγ.comp continuous_id).prodMk continuous_const)
  have hD (t : ℝ) (x : K) : HasDerivAt
      (fun s : ℝ => compactRightTranslate (γ (Multiplicative.ofAdd s)) u x)
      (compactRightTranslate (γ (Multiplicative.ofAdd t)) du x) t := by
    have ht : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h := (hu (x * γ (Multiplicative.ofAdd t))).scomp_of_eq t ht (sub_self t).symm
    have he (s : ℝ) : x * γ (Multiplicative.ofAdd t) * γ (Multiplicative.ofAdd (s - t)) =
        x * γ (Multiplicative.ofAdd s) := by
      rw [mul_assoc, ← map_mul]
      change x * γ (Multiplicative.ofAdd (t + (s - t))) = _
      rw [show t + (s - t) = s by abel]
    simpa only [one_smul, comp_def, compactRightTranslate_apply, he] using h
  simpa using hasDerivAt_of_compactPointwise hc hD 0

/-- Continuous pointwise infinitesimal left translation differentiates
left translation in the supremum norm. -/
theorem hasDerivAt_compactLeftTranslate
    (γ : Multiplicative ℝ →* K) (hγ : Continuous γ) (u du : C(K, V))
    (hu : ∀ x, HasDerivAt (fun t : ℝ => u (γ (Multiplicative.ofAdd t) * x)) (du x) 0) :
    HasDerivAt (fun t : ℝ => compactLeftTranslate (γ (Multiplicative.ofAdd t)) u) du 0 := by
  have hc : Continuous (fun t : ℝ => compactLeftTranslate (γ (Multiplicative.ofAdd t)) du) :=
    continuous_compactLeftTranslate.comp ((hγ.comp continuous_id).prodMk continuous_const)
  have hD (t : ℝ) (x : K) : HasDerivAt
      (fun s : ℝ => compactLeftTranslate (γ (Multiplicative.ofAdd s)) u x)
      (compactLeftTranslate (γ (Multiplicative.ofAdd t)) du x) t := by
    have ht : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h := (hu (γ (Multiplicative.ofAdd t) * x)).scomp_of_eq t ht (sub_self t).symm
    have he (s : ℝ) : γ (Multiplicative.ofAdd (s - t)) * (γ (Multiplicative.ofAdd t) * x) =
        γ (Multiplicative.ofAdd s) * x := by
      rw [← mul_assoc, ← map_mul]
      change γ (Multiplicative.ofAdd (s - t + t)) * x = _
      rw [sub_add_cancel]
    simpa only [one_smul, comp_def, compactLeftTranslate_apply, he] using h
  simpa using hasDerivAt_of_compactPointwise hc hD 0

/-- Derivatives along two curves through the identity add when the
curves are multiplied. -/
theorem hasDerivAt_compactRightTranslate_mul
    {g h : ℝ → K} (hg₀ : g 0 = 1) (hh₀ : h 0 = 1) (hgc : ContinuousAt g 0)
    {u u₁ u₂ : C(K, V)}
    (hg : HasDerivAt (fun t => compactRightTranslate (g t) u) u₁ 0)
    (hh : HasDerivAt (fun t => compactRightTranslate (h t) u) u₂ 0) :
    HasDerivAt (fun t => compactRightTranslate (g t * h t) u) (u₁ + u₂) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg hh ⊢
  have hg' : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 1) := hg₀ ▸ hgc.mono_left nhdsWithin_le_nhds
  have hh' := continuous_compactRightTranslate.continuousAt.tendsto.comp (hg'.prodMk_nhds hh)
  have hlim := hg.add hh'
  simp only [zero_add, hg₀, hh₀, mul_one, compactRightTranslate_one] at hlim ⊢
  convert hlim using 1
  ext t x
  simp only [comp_def, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, compactRightTranslate_apply, ← mul_assoc]
  rw [← smul_add]
  congr 1
  abel

/-- The derivative along an ordered product of translation curves through
the identity is the sum of their derivatives. -/
theorem hasDerivAt_compactRightTranslate_prod {n : ℕ} (g : Fin n → ℝ → K)
    (u : C(K, V)) (d : Fin n → C(K, V))
    (hg₀ : ∀ i, g i 0 = 1) (hgc : ∀ i, ContinuousAt (g i) 0)
    (hg : ∀ i, HasDerivAt (fun t => compactRightTranslate (g i t) u) (d i) 0) :
    HasDerivAt (fun t => compactRightTranslate (List.ofFn fun i => g i t).prod u)
      (∑ i, d i) 0 := by
  induction n with
  | zero => simpa using hasDerivAt_const (0 : ℝ) u
  | succ n ih =>
    have htail := ih (fun i => g i.succ) (fun i => d i.succ)
      (fun i => hg₀ i.succ) (fun i => hgc i.succ) (fun i => hg i.succ)
    have htail₀ : (List.ofFn fun i : Fin n => g i.succ 0).prod = 1 := by simp [hg₀]
    simpa only [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ] using
      hasDerivAt_compactRightTranslate_mul (hg₀ 0) htail₀ (hgc 0) (hg 0) htail

end Langlands.Analysis
