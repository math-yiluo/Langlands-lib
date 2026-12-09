import Langlands.Covering.KazhdanPatterson.KPNormalizedCoefficientDivisorReduction
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist
import Langlands.Global.Factors.FiniteComparisonProof
import Langlands.Group.GL.InversionRoots
import Mathlib.Analysis.Complex.Convex

/-! # Continuation along a line transverse to a simple-root divisor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set MeasureTheory NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic NormalizedIntertwiningOperator
open Langlands.Global.FunctionalEquationComparison
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

/-- The parameter line with successive differences `z / n`. -/
def kpSimpleDivisorParameter (n : ℕ) {r : ℕ} (z : ℂ) : Fin r → ℂ :=
  fun k => ((-(k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * z

@[simp] theorem kpSimpleDivisorParameter_zero (n r : ℕ) :
    kpSimpleDivisorParameter n (r := r) 0 = 0 := by
  ext k
  simp [kpSimpleDivisorParameter]

theorem differentiable_kpSimpleDivisorParameter (n r : ℕ) :
    Differentiable ℂ (kpSimpleDivisorParameter n (r := r)) := by
  unfold kpSimpleDivisorParameter
  fun_prop

private theorem kpSimpleDivisorParameter_re (n : ℕ) {r : ℕ} (z : ℂ) (k : Fin r) :
    (kpSimpleDivisorParameter n z k).re = -(k.val : ℝ) / (n : ℝ) * z.re := by
  simp [kpSimpleDivisorParameter, Complex.mul_re]

theorem kpSimpleDivisorParameter_gap {n r : ℕ} [NeZero n] {i j : Fin r}
    (hij : j.val = i.val + 1) (z : ℂ) :
    (n : ℂ) * (kpSimpleDivisorParameter n z i - kpSimpleDivisorParameter n z j) = z := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hj : (j.val : ℂ) = (i.val : ℂ) + 1 := by exact_mod_cast hij
  simp only [kpSimpleDivisorParameter, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_natCast]
  rw [hj]
  field_simp [hn]
  ring

private theorem kpSimpleDivisorParameter_dominant {n r : ℕ} [NeZero n] (l : Fin r → ℝ) :
    ∃ B : ℝ, ∀ z : ℂ, B < z.re →
      IsKPEisensteinDominant (fun k => l k + (kpSimpleDivisorParameter n z k).re) := by
  let M := ∑ k, |l k|
  have hM (k : Fin r) : |l k| ≤ M :=
    Finset.single_le_sum (fun a _ => abs_nonneg (l a)) (Finset.mem_univ k)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨(1 + 2 * M) * (n : ℝ), fun z hz k m hkm => ?_⟩
  have hm : (m.val : ℝ) = (k.val : ℝ) + 1 := by exact_mod_cast hkm
  have hg := (lt_div_iff₀ hn).mpr hz
  have hp : (kpSimpleDivisorParameter n z k).re - (kpSimpleDivisorParameter n z m).re =
      z.re / (n : ℝ) := by
    rw [kpSimpleDivisorParameter_re, kpSimpleDivisorParameter_re, hm]
    ring
  linarith [neg_abs_le (l k), le_abs_self (l m), hM k, hM m]

private theorem kpSimpleDivisorParameter_mem_strip {n r : ℕ} [NeZero n] {l : Fin r → ℝ}
    (hl : ∀ k m : Fin r, k < m → (n : ℝ) * (l m - l k) < 1)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ∀ k m : Fin r, k < m →
      (n : ℝ) * ((l m + (kpSimpleDivisorParameter n z m).re) -
        (l k + (kpSimpleDivisorParameter n z k).re)) < 1 := by
  intro k m hkm
  have hkm' : (k.val : ℝ) ≤ m.val := by exact_mod_cast (Fin.le_iff_val_le_val.mp hkm.le)
  have hp : (kpSimpleDivisorParameter n z m).re ≤ (kpSimpleDivisorParameter n z k).re := by
    rw [kpSimpleDivisorParameter_re, kpSimpleDivisorParameter_re]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (neg_le_neg hkm') (by positivity)) hz
  exact (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)).trans_lt (hl k m hkm)

private theorem exists_completedFamily {K : Type u} [Field K] [NumberField K] {r : ℕ}
    (χ : Fin r → Fin r → HeckeCharacter K) {Λ : ℂ → ℂ}
    (hΛ : (1 : HeckeCharacter K).IsCompletedLFunction Λ) {i j : Fin r} (hχ : χ i j = 1) :
    ∃ L : Fin r → Fin r → ℂ → ℂ,
      (∀ k m : Fin r, k < m → (χ k m).IsCompletedLFunction (L k m)) ∧ L i j = Λ := by
  classical
  let L : Fin r → Fin r → ℂ → ℂ := fun k m =>
    if (k, m) = (i, j) then Λ else Classical.choose (χ k m).exists_isCompletedLFunction
  refine ⟨L, fun k m _ => ?_, by simp [L]⟩
  dsimp only [L]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rwa [hχ]
  · exact Classical.choose_spec (χ k m).exists_isCompletedLFunction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ w, TopologicalSpace (D.localCocycle w).Extension]
  [∀ w, IsTopologicalGroup (D.localCocycle w).Extension]
  (hOpen : ∀ᶠ w in cofinite, IsOpen (D.liftedLevel w : Set (D.localCocycle w).Extension))
  (hπ : ∀ w, IsLocalHomeomorph (projection (D.localCocycle w)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "AdeleMeasure" => @Measure (Adeles K) (borel (Adeles K))

/-- Suppose the simple root has trivial character and the base parameter lies in the
    strip of holomorphy. Along the line `kpSimpleDivisorParameter`, a holomorphic
    function `J` on the right half-plane agrees with the unnormalized integral
    multiplied by `Λ(1+z)/Λ(z)` in the range of convergence. If `J` has a right
    limit `a` at zero, the normalized value is `E₀(0) * a`, where `E₀` is the
    reflection scalar of the trivial completed L-function `Λ`. -/
def KPSimpleDivisorContinuationStatement : Prop :=
  ∀ (μ : AdeleMeasure)
    (N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ),
    IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N →
  ∀ (ω : M →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  ∀ (i j : Fin r), j.val = i.val + 1 →
  ∀ (χ : Fin r → Fin r → HeckeCharacter K),
    (∀ k m : Fin r, k < m → IsKPRootPowerHeckeCharacter D c ω k m (χ k m)) → χ i j = 1 →
  ∀ f ∈ S ω, ∀ g : E,
    (∀ k m : Fin r, k < m → (n : ℝ) * (l m - l k) < 1) →
  ∀ (Λ E₀ : ℂ → ℂ), (1 : HeckeCharacter K).IsCompletedLFunction Λ →
    NonzeroMeromorphic Λ → Differentiable ℂ E₀ →
    (∀ᶠ z in codiscrete ℂ, Λ z = E₀ z * Λ (1 - z)) →
  ∀ (J : ℂ → ℂ) (a : ℂ), DifferentiableOn ℂ J {z : ℂ | 0 < z.re} →
    Tendsto (fun u : ℝ => J (u : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 a) →
    (∃ B : ℝ, ∀ z : ℂ, B < z.re →
      letI := D.adelicTopology
      Λ (1 + z) * borelIntertwiningIntegral
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ (Equiv.swap i j)
        (flatBorelFamily P f (kpSimpleDivisorParameter n z)) g = Λ z * J z) →
    N (Equiv.swap i j) f g = E₀ 0 * a

theorem kpSimpleDivisorContinuation :
    KPSimpleDivisorContinuationStatement D c hOpen hπ hA σ hσ ε := by
  classical
  intro μ N hN ω l hω hl i j hij χ hχ htriv f hf g hstrip Λ E₀ hΛ hΛnz hE₀ hFE J a hJ hlim hmatch
  have htriv' : (χ i j)⁻¹ = 1 := by
    rw [htriv]
    apply ContinuousMonoidHom.ext
    intro x
    change (1 : ℂˣ)⁻¹ = 1
    exact inv_one
  obtain ⟨L, hL, hLi⟩ := exists_completedFamily χ hΛ htriv
  obtain ⟨L', hL', hLi'⟩ := exists_completedFamily (fun k m => (χ k m)⁻¹) hΛ htriv'
  let w := Equiv.swap i j
  let F := flatBorelFamily P f
  let Q : ℂ → Fin r → ℂ := kpSimpleDivisorParameter n
  let G : (Fin r → ℂ) → ℂ := fun ν => N w (F ν) g
  letI := D.adelicTopology
  let I : ℂ → ℂ := fun z => borelIntertwiningIntegral
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w (F (Q z)) g
  obtain ⟨hNd, hNe⟩ := hN ω l hω hl χ hχ L L' hL hL' w f hf F
    (isFlatBorelFamily_flatBorelFamily P f) g
  have hinv : Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1) = {(i, j)} :=
    permutationInversions_adjacentSwap hij.symm
  have hroot (z : ℂ) : (n : ℂ) * (Q z i - Q z j) = z := kpSimpleDivisorParameter_gap hij z
  have hQ : Differentiable ℂ Q := differentiable_kpSimpleDivisorParameter n r
  have hQ0 : Q 0 = 0 := kpSimpleDivisorParameter_zero n r
  have hD : DifferentiableOn ℂ (G ∘ Q) {z : ℂ | 0 < z.re} :=
    hNd.comp hQ.differentiableOn fun z hz => kpSimpleDivisorParameter_mem_strip hstrip
      (le_of_lt (show 0 < z.re from hz))
  have hG0 : ContinuousAt (G ∘ Q) 0 := by
    have hmem : ∀ k m : Fin r, k < m →
        (n : ℝ) * ((l m + (Q 0 m).re) - (l k + (Q 0 k).re)) < 1 := by
      simpa only [hQ0, Pi.zero_apply, Complex.zero_re, add_zero] using hstrip
    exact (hNd.differentiableAt ((isOpen_strip n l).mem_nhds hmem)).continuousAt.comp
      hQ.continuous.continuousAt
  obtain ⟨B, hB⟩ := hmatch
  obtain ⟨C, hC⟩ := kpSimpleDivisorParameter_dominant (n := n) l
  let H : Set ℂ := {z | 0 < z.re}
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  let z₀ : ℂ := ((max 0 (max B C) + 1 : ℝ) : ℂ)
  have hz₀ : max 0 (max B C) < z₀.re := by simp [z₀]
  have hzH : z₀ ∈ H := (le_max_left _ _).trans_lt hz₀
  have hlarge : ∀ᶠ z in 𝓝[≠] z₀, max 0 (max B C) < z.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀)
  have hplus : Tendsto (fun z : ℂ => 1 + z) (𝓝[≠] z₀) (𝓝[≠] (1 + z₀)) := by
    apply tendsto_inf.mpr
    refine ⟨((continuous_const.add continuous_id).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds, tendsto_principal.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [mem_compl_iff, mem_singleton_iff, add_right_inj] using hz
  have hminus := reflection_tendsto z₀
  have heq : ∀ᶠ z in 𝓝[≠] z₀, (G ∘ Q) z = E₀ z * J z := by
    filter_upwards [hlarge, hplus.eventually (hΛnz.1 (1 + z₀)).eventually_analyticAt,
      hminus.eventually (hΛnz.1 (1 - z₀)).eventually_analyticAt,
      hminus.eventually (hΛnz.eventually_ne_zero (1 - z₀)),
      hFE.filter_mono (nhdsNE_le_codiscrete z₀)] with z hz ha hb hnz hε
    have hBz : B < z.re := ((le_max_left B C).trans (le_max_right 0 _)).trans_lt hz
    have hCz : C < z.re := ((le_max_right B C).trans (le_max_right 0 _)).trans_lt hz
    have hr : ∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
        AnalyticAt ℂ (L p.1 p.2) (1 + n * (Q z p.1 - Q z p.2)) ∧
        AnalyticAt ℂ (L' p.1 p.2) (1 - n * (Q z p.1 - Q z p.2)) := by
      intro p hp
      rw [hinv, Finset.mem_singleton] at hp
      subst p
      simpa only [hLi, hLi', hroot] using And.intro ha hb
    have hNeq : Λ (1 + z) * I z = Λ (1 - z) * G (Q z) := by
      simpa only [hinv, Finset.prod_singleton, hLi, hLi', hroot] using hNe (Q z) (hC z hCz) hr
    apply mul_left_cancel₀ hnz
    calc
      Λ (1 - z) * G (Q z) = Λ (1 + z) * I z := hNeq.symm
      _ = Λ z * J z := hB z hBz
      _ = Λ (1 - z) * (E₀ z * J z) := by rw [hε]; ring
  have hEqOn : EqOn (G ∘ Q) (fun z => E₀ z * J z) H :=
    (hD.analyticOnNhd hH).eqOn_of_preconnected_of_frequently_eq
      ((hE₀.differentiableOn.mul hJ).analyticOnNhd hH)
      (convex_halfSpace_re_gt 0).isPreconnected hzH heq.frequently
  have hreal : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlimN : Tendsto (fun u : ℝ => (G ∘ Q) (u : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (E₀ 0 * a)) := by
    apply Tendsto.congr' ?_ ((hE₀.continuous.continuousAt.tendsto.comp hreal).mul hlim)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
    exact (hEqOn (show (u : ℂ) ∈ H by simpa [H] using hu)).symm
  have hval := tendsto_nhds_unique (hG0.tendsto.comp hreal) hlimN
  simpa only [Function.comp_apply, hQ0, G, F, flatBorelFamily_zero] using hval

end Langlands.KazhdanPatterson
