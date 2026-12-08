import Langlands.Covering.KazhdanPatterson.KPComplexJacquetStep
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetKazhdanInduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactWords

/-!
# Polynomial weights in the Jacquet integral are right derivatives

For every polynomial function `p` of the coordinates of the unipotent group there are finitely
many words `w` of matrices and entire functions `c_w` of the parameter such that, far enough in
the dominant region, `∫ ē · p · G(w₀⁻¹ n) = ∑_w c_w(s) ∫ ē · (R(w) G)(w₀⁻¹ n)` for every `G` in
the principal series. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.KazhdanPatterson.WeightedPolynomial
open Langlands.NormalizedIntertwining.Archimedean (iteratedRightDerivative)

variable {n : ℕ}

local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "P" => Fin (n + 1) → ℂ

/-- The sum `∑ c_w(s) ∫ ē · (R(w) G)(w₀⁻¹ n)` attached to a list of words with coefficients. -/
def wordSum (l : List (List M × (P → ℂ))) (s : P)
    (G : Langlands.GeneralLinear (n + 1) ℂ → ℂ) : ℂ :=
  (l.map fun wc => wc.2 s * jac (nPic (iteratedRightDerivative ℂ wc.1 G))).sum

/-- A family `s ↦ f s` of polynomial functions is reachable for the weights `k` if, far enough in
the dominant region, the Jacquet functional of `f s` times a principal-series function is a
combination of Jacquet functionals of right derivatives, with entire coefficients. -/
def Reachable (k : Fin (n + 1) → ℤ) (f : P → PolyFun (n + 1)) : Prop :=
  ∃ (W : ℕ) (L : ℝ) (l : List (List M × (P → ℂ))),
    (∀ s, f s ∈ wS (n + 1) W) ∧ (∀ wc ∈ l, Differentiable ℂ wc.2) ∧
    ∀ s, IsDeep L s → ∀ G ∈ principalSeries ℂ (n + 1) (kpComplexCharacterFamily k s),
      jac (fun x => f s x * nPic G x) = wordSum l s G

theorem wordSum_append (l₁ l₂ : List (List M × (P → ℂ))) (s : P)
    (G : Langlands.GeneralLinear (n + 1) ℂ → ℂ) :
    wordSum (l₁ ++ l₂) s G = wordSum l₁ s G + wordSum l₂ s G := by
  simp [wordSum, List.map_append, List.sum_append]

theorem wordSum_smul (c : P → ℂ) (l : List (List M × (P → ℂ))) (s : P)
    (G : Langlands.GeneralLinear (n + 1) ℂ → ℂ) :
    wordSum (l.map fun wc => (wc.1, fun s => c s * wc.2 s)) s G = c s * wordSum l s G := by
  induction l with
  | nil => simp [wordSum]
  | cons wc l ih =>
    simp only [wordSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem wordSum_append_word (X : M) (l : List (List M × (P → ℂ))) (s : P)
    (G : Langlands.GeneralLinear (n + 1) ℂ → ℂ) :
    wordSum (l.map fun wc => (wc.1 ++ [X], wc.2)) s G =
      wordSum l s (rightDerivative (matrixModel ℂ (n + 1)) X G) := by
  induction l with
  | nil => simp [wordSum]
  | cons wc l ih =>
    simp only [wordSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, NormalizedIntertwining.Archimedean.CompactWords.iteratedRightDerivative_append_singleton]

theorem integrable_of_wS {k : Fin (n + 1) → ℤ} {s : P} {W : ℕ} (hs : IsDeep ((W : ℝ) / 2) s)
    {G : Langlands.GeneralLinear (n + 1) ℂ → ℂ}
    (hG : G ∈ principalSeries ℂ (n + 1) (kpComplexCharacterFamily k s))
    {f : PolyFun (n + 1)} (hf : f ∈ wS (n + 1) W) :
    Integrable (fun x => f x * nPic G x) (coordMeasure (n + 1)) :=
  integrable_mul_nPic k hs hG hf

namespace Reachable

variable {k : Fin (n + 1) → ℤ}

theorem zero : Reachable k fun _ => 0 :=
  ⟨0, 0, [], fun _ => (wS _ _).zero_mem, by simp, fun s _ G _ => by
    simp [wordSum, jac]⟩

theorem one : Reachable k fun _ => 1 :=
  ⟨0, 0, [([], fun _ => 1)], fun _ => one_mem_weightSpace _ le_rfl,
    by simp [differentiable_const], fun s _ G _ => by
    simp [wordSum, iteratedRightDerivative]⟩

theorem add {f g : P → PolyFun (n + 1)} (hf : Reachable k f) (hg : Reachable k g) :
    Reachable k (f + g) := by
  obtain ⟨W₁, L₁, l₁, hW₁, hd₁, hl₁⟩ := hf
  obtain ⟨W₂, L₂, l₂, hW₂, hd₂, hl₂⟩ := hg
  refine ⟨max W₁ W₂, max (max L₁ L₂) ((max W₁ W₂ : ℕ) / 2), l₁ ++ l₂,
    fun s => (wS _ _).add_mem (weightSpace_mono _ (by exact_mod_cast le_max_left _ _) (hW₁ s))
      (weightSpace_mono _ (by exact_mod_cast le_max_right _ _) (hW₂ s)),
    fun wc hwc => ?_, fun s hs G hG => ?_⟩
  · rcases List.mem_append.mp hwc with h | h
    · exact hd₁ wc h
    · exact hd₂ wc h
  · have hs₁ : IsDeep L₁ s := hs.mono (le_trans (le_max_left _ _) (le_max_left _ _))
    have hs₂ : IsDeep L₂ s := hs.mono (le_trans (le_max_right _ _) (le_max_left _ _))
    have hsW₁ : IsDeep ((W₁ : ℝ) / 2) s := hs.mono (le_trans (by
      have : (W₁ : ℝ) ≤ (max W₁ W₂ : ℕ) := by exact_mod_cast le_max_left _ _
      linarith) (le_max_right _ _))
    have hsW₂ : IsDeep ((W₂ : ℝ) / 2) s := hs.mono (le_trans (by
      have : (W₂ : ℝ) ≤ (max W₁ W₂ : ℕ) := by exact_mod_cast le_max_right _ _
      linarith) (le_max_right _ _))
    have i₁ := integrable_of_wS hsW₁ hG (hW₁ s)
    have i₂ := integrable_of_wS hsW₂ hG (hW₂ s)
    have h : (fun x => (f + g) s x * nPic G x) =
        (fun x => f s x * nPic G x) + fun x => g s x * nPic G x := by
      funext x; simp [add_mul]
    rw [h, jac_add i₁ i₂ i₁.aestronglyMeasurable i₂.aestronglyMeasurable, hl₁ s hs₁ G hG,
      hl₂ s hs₂ G hG, wordSum_append]

theorem smul {f : P → PolyFun (n + 1)} (hf : Reachable k f) {c : P → ℂ}
    (hc : Differentiable ℂ c) : Reachable k fun s => c s • f s := by
  obtain ⟨W, L, l, hW, hd, hl⟩ := hf
  refine ⟨W, L, l.map fun wc => (wc.1, fun s => c s * wc.2 s),
    fun s => (wS _ _).smul_mem _ (hW s), ?_, fun s hs G hG => ?_⟩
  · intro wc hwc
    obtain ⟨wc', hwc', rfl⟩ := List.mem_map.mp hwc
    exact hc.mul (hd wc' hwc')
  · rw [wordSum_smul, ← hl s hs G hG]
    unfold jac
    rw [← integral_const_mul]
    congr 1; funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem congr {f g : P → PolyFun (n + 1)} (hf : Reachable k f) (h : f = g) : Reachable k g :=
  h ▸ hf

/-- **The real step.** -/
theorem step {f : P → PolyFun (n + 1)} (hf : Reachable k f) {δ : ℕ} {X : M}
    (hX : IsWMat δ (constMat X)) :
    Reachable k fun s x => qMul k s X x * f s x - fderiv ℝ (f s) x (vField X x) := by
  obtain ⟨W, L, l, hW, hd, hl⟩ := hf
  refine ⟨W + (n + 1) + δ + 1, max L (((W + 2 * (n + 1) + δ : ℕ) : ℝ) / 2),
    l.map fun wc => (wc.1 ++ [X], wc.2), fun s => ?_, ?_, fun s hs G hG => ?_⟩
  · have h1 := mul_mem_weightSpace _ (qMul_mem hX k s) (hW s)
    have h2 := fieldDeriv_mem_weightSpace (coordHt (r := n + 1)) (vField X) δ
      (fun e => vField_mem_wS hX e) (hW s)
    refine (wS _ _).sub_mem (weightSpace_mono _ ?_ h1) (weightSpace_mono _ ?_ h2)
    · push_cast; omega
    · push_cast; omega
  · intro wc hwc
    obtain ⟨wc', hwc', rfl⟩ := List.mem_map.mp hwc
    exact hd wc' hwc'
  · have hsL : IsDeep L s := hs.mono (le_max_left _ _)
    have hs' : IsDeep (((W + 2 * (n + 1) + δ : ℕ) : ℝ) / 2) s := hs.mono (le_max_right _ _)
    rw [← jac_mul_nPic_rightDerivative k hX hs' hG (hW s), wordSum_append_word,
      hl s hsL _ (rightDerivative_mem_principalSeries _ hG X)]

end Reachable

end Langlands.KazhdanPatterson.SeminormBound
