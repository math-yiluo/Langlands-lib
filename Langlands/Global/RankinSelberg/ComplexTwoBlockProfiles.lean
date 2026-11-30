import Langlands.Global.RankinSelberg.ComplexJacquetRegularity
import Langlands.Global.RankinSelberg.ComplexJacquetMultiplicityOne

/-! # Compact profiles and their canonical Jacquet families

The compact profiles of fixed angular weights form a complex vector space, and the canonical
continued Jacquet family of a profile depends linearly on it, commutes with right unitary
translation, takes values in the exact Whittaker model, is smooth and holomorphic, and grows
at most polynomially in the height uniformly for exponents in a compact set. -/

noncomputable section

open scoped Classical ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockProfiles

open Langlands.Archimedean (matrixModel unitaryCompact rightTranslation_mem_kFiniteFunctions_principalSeries)
open Langlands.Archimedean.ComplexPrincipalSeriesExtension (eq_of_eqOn_unitary extensionLinear
  finiteDimensional_translate)
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.Whittaker (rightTranslation)
open ComplexCompactProfileFamily (characterList IsCompactProfile standardSection standardSection_mem
  standardSection_unitary compactRestriction)
open ComplexGodementWhittakerFamily (HasUniformSimpleRootBound)
open ComplexJacquetContinuation (canonicalJacquetFamily canonicalJacquetFamily_properties
  continuedJacquetFamilies continuedJacquetFamilies_apply continuedJacquet
  continuedJacquetFamilies_rightTranslation complexJacquetRegularity exists_height_bound_of_uniformGauge)
open ComplexJacquetMultiplicityOne (complexJacquetMultiplicityOne)
open ComplexLocalIwasawa (alpha)
open RealConvergenceAnalysis (rootPos)

section Profiles

variable {n : ℕ}

/-- The compact profiles of the angular weights `l` form a submodule of the functions on
`U(n)`. -/
def profiles (l : Fin n → ℤ) : Submodule ℂ (Matrix.unitaryGroup (Fin n) ℂ → ℂ) where
  carrier := {φ | IsCompactProfile l φ}
  zero_mem' := by
    refine ⟨continuous_const, ?_, fun a k => by simp⟩
    have h : Set.range (fun k : Matrix.unitaryGroup (Fin n) ℂ =>
        fun x : Matrix.unitaryGroup (Fin n) ℂ => (0 : Matrix.unitaryGroup (Fin n) ℂ → ℂ) (x * k)) ⊆
        {0} := by
      rintro _ ⟨k, rfl⟩
      rfl
    exact Submodule.finiteDimensional_of_le ((Submodule.span_mono h).trans
      (by rw [Submodule.span_singleton_eq_bot.mpr rfl]))
  add_mem' := by
    intro φ ψ hφ hψ
    refine ⟨hφ.1.add hψ.1, ?_, fun a k => ?_⟩
    · have := hφ.2.1
      have := hψ.2.1
      refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun k :
        Matrix.unitaryGroup (Fin n) ℂ => fun x => φ (x * k)) ⊔ Submodule.span ℂ (Set.range fun k :
          Matrix.unitaryGroup (Fin n) ℂ => fun x => ψ (x * k))) ?_
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)
    · change φ _ + ψ _ = _ * (φ k + ψ k)
      rw [hφ.2.2 a k, hψ.2.2 a k, mul_add]
  smul_mem' := by
    intro c φ hφ
    refine ⟨hφ.1.const_smul c, ?_, fun a k => ?_⟩
    · have := hφ.2.1
      refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun k :
        Matrix.unitaryGroup (Fin n) ℂ => fun x => φ (x * k))) ?_
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)
    · change c * φ _ = _ * (c * φ k)
      rw [hφ.2.2 a k]
      ring

theorem mem_profiles {l : Fin n → ℤ} {φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ} :
    φ ∈ profiles l ↔ IsCompactProfile l φ := Iff.rfl

/-- Right translates of a compact profile are compact profiles. -/
theorem translate_mem_profiles {l : Fin n → ℤ} {φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ}
    (hφ : IsCompactProfile l φ) (k : Matrix.unitaryGroup (Fin n) ℂ) :
    IsCompactProfile l (fun x => φ (x * k)) := by
  refine ⟨hφ.1.comp (continuous_id.mul continuous_const), finiteDimensional_translate hφ.2.1 k,
    fun a κ => ?_⟩
  change φ (_ * κ * k) = _ * φ (κ * k)
  rw [mul_assoc, hφ.2.2]

/-- A compact profile lies in the span of its right translates, which consists of compact
profiles. -/
theorem span_translates_le_profiles {l : Fin n → ℤ} {φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ}
    (hφ : IsCompactProfile l φ) :
    Submodule.span ℂ (Set.range fun k : Matrix.unitaryGroup (Fin n) ℂ => fun x => φ (x * k)) ≤
      profiles l := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  exact translate_mem_profiles hφ k

end Profiles

variable {r : ℕ}
local notation "P" => Fin (r + 1) → ℂ
local notation "G" => Langlands.GeneralLinear (r + 1) ℂ
local notation "U" => Matrix.unitaryGroup (Fin (r + 1)) ℂ
local notation "L" => Fin (r + 1) → ℤ

theorem compactRestriction_standardSection (p : P) (φ : U → ℂ) :
    compactRestriction (standardSection p φ) = φ := by
  funext k
  exact standardSection_unitary p φ k

/-- The exact standard vector of a compact profile at the exponent `p`. -/
def standardVector (l : L) (p : P) {φ : U → ℂ} (hφ : IsCompactProfile l φ) :
    Automorphic.complexStandardKFinite (r + 1) (characterList l p) :=
  ⟨standardSection p φ, standardSection_mem hφ p⟩

/-- The canonical family of a profile is the linear family of its standard vector at any
reference exponent. -/
theorem canonicalJacquetFamily_eq_continued (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) (l : L)
    {φ : U → ℂ} (hφ : IsCompactProfile l φ) (p : P) :
    canonicalJacquetFamily μ a l φ hφ = continuedJacquetFamilies μ a l p (standardVector l p hφ) := by
  rw [continuedJacquetFamilies_apply]
  exact ComplexJacquetContinuation.canonicalJacquetFamily_congr μ a l _ _ (compactRestriction_standardSection p φ).symm

/-- At the exponent `p` the canonical family of a profile is the continued Jacquet functional
of its standard vector. -/
theorem canonicalJacquetFamily_eq_continuedJacquet (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) (l : L)
    {φ : U → ℂ} (hφ : IsCompactProfile l φ) (p : P) :
    canonicalJacquetFamily μ a l φ hφ p = continuedJacquet μ a l p (standardVector l p hφ) := by
  rw [canonicalJacquetFamily_eq_continued μ a l hφ p]
  rfl

theorem standardSection_add (p : P) (φ ψ : U → ℂ) :
    standardSection p (φ + ψ) = standardSection p φ + standardSection p ψ :=
  (extensionLinear _).map_add φ ψ

theorem standardSection_smul (p : P) (c : ℂ) (φ : U → ℂ) :
    standardSection p (c • φ) = c • standardSection p φ :=
  (extensionLinear _).map_smul c φ

/-- The canonical families of the compact profiles of weights `l`, as a linear map. -/
def profileFamily (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) (l : L) : profiles l →ₗ[ℂ] (P → G → ℂ) where
  toFun φ := canonicalJacquetFamily μ a l φ.1 φ.2
  map_add' φ ψ := by
    have hsum : standardVector l 0 (φ + ψ).2 = standardVector l 0 φ.2 + standardVector l 0 ψ.2 :=
      Subtype.ext (standardSection_add 0 φ.1 ψ.1)
    rw [canonicalJacquetFamily_eq_continued μ a l (φ + ψ).2 0,
      canonicalJacquetFamily_eq_continued μ a l φ.2 0, canonicalJacquetFamily_eq_continued μ a l ψ.2 0,
      hsum, map_add]
  map_smul' c φ := by
    have hsmul : standardVector l 0 (c • φ).2 = c • standardVector l 0 φ.2 :=
      Subtype.ext (standardSection_smul 0 c φ.1)
    rw [canonicalJacquetFamily_eq_continued μ a l (c • φ).2 0,
      canonicalJacquetFamily_eq_continued μ a l φ.2 0, hsmul, map_smul]
    rfl

@[simp]
theorem profileFamily_apply (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) (l : L) (φ : profiles l) :
    profileFamily μ a l φ = canonicalJacquetFamily μ a l φ.1 φ.2 := rfl

/-- The canonical family commutes with right unitary translation of the profile. -/
theorem canonicalJacquetFamily_translate (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) (l : L)
    {φ : U → ℂ} (hφ : IsCompactProfile l φ) (k : U) (q : P) (g : G) :
    canonicalJacquetFamily μ a l (fun x => φ (x * k)) (translate_mem_profiles hφ k) q g =
      canonicalJacquetFamily μ a l φ hφ q (g * Unitary.toUnits k) := by
  let kK : unitaryCompact ℂ (r + 1) := ⟨Unitary.toUnits k, k.2⟩
  have h : (standardVector l 0 (translate_mem_profiles hφ k)).val =
      rightTranslation ℂ G kK.val (standardVector l 0 hφ).val := by
    have hmem := rightTranslation_mem_kFiniteFunctions_principalSeries _ (unitaryCompact ℂ (r + 1))
      (standardVector l 0 hφ).2 kK.2
    refine eq_of_eqOn_unitary (standardVector l 0 (translate_mem_profiles hφ k)).2.1 hmem.1
      fun x hx => ?_
    let κ : U := ⟨x.val, hx⟩
    have hκ : x = Unitary.toUnits κ := Units.ext rfl
    rw [hκ]
    change standardSection 0 (fun y => φ (y * k)) (Unitary.toUnits κ) =
      standardSection 0 φ (Unitary.toUnits κ * Unitary.toUnits k)
    rw [← map_mul, standardSection_unitary, standardSection_unitary]
  rw [canonicalJacquetFamily_eq_continued μ a l (translate_mem_profiles hφ k) 0,
    canonicalJacquetFamily_eq_continued μ a l hφ 0,
    continuedJacquetFamilies_rightTranslation μ a l 0 q kK _ _ h]
  rfl

/-- The value of the canonical family of `-a` lies in the exact Whittaker model for `ψ_a`. -/
theorem canonicalJacquetFamily_mem_model (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) (l : L)
    {φ : U → ℂ} (hφ : IsCompactProfile l φ) (q : P) :
    canonicalJacquetFamily μ (-a) l φ hφ q ∈ complexWhittakerModel r (characterList l q) a := by
  have h := (complexJacquetMultiplicityOne r μ (-a) l q).2
  rw [neg_neg] at h
  rw [h, canonicalJacquetFamily_eq_continuedJacquet]
  exact ⟨_, rfl⟩

/-- The canonical family is smooth in the group variable. -/
theorem contMDiff_canonicalJacquetFamily (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) (l : L)
    {φ : U → ℂ} (hφ : IsCompactProfile l φ) (q : P) :
    ContMDiff (matrixModel ℂ (r + 1)) 𝓘(ℝ, ℂ) ∞ (canonicalJacquetFamily μ a l φ hφ q) := by
  rw [canonicalJacquetFamily_eq_continuedJacquet]
  exact (complexJacquetRegularity r μ a l q _).1

/-- The canonical family is holomorphic in the exponents. -/
theorem differentiable_canonicalJacquetFamily (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) (l : L)
    {φ : U → ℂ} (hφ : IsCompactProfile l φ) (g : G) :
    Differentiable ℂ (fun q => canonicalJacquetFamily μ a l φ hφ q g) :=
  (canonicalJacquetFamily_properties μ a l φ hφ).2.1 g

/-! ### Uniform growth on compact sets of exponents -/

theorem hasUniformSimpleRootBound_empty {W : (Fin (r + 1) → ℂ) → G → ℂ} :
    HasUniformSimpleRootBound (∅ : Set (Fin (r + 1) → ℂ)) W :=
  ⟨0, fun _ => ⟨0, le_rfl, fun q hq => absurd hq (Set.notMem_empty q)⟩⟩

theorem hasUniformSimpleRootBound_mono {W : (Fin (r + 1) → ℂ) → G → ℂ}
    {S T : Set (Fin (r + 1) → ℂ)} (hST : S ⊆ T)
    (h : HasUniformSimpleRootBound T W) : HasUniformSimpleRootBound S W := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun J => by
    obtain ⟨C, hC, hb⟩ := hN J
    exact ⟨C, hC, fun q hq => hb q (hST hq)⟩⟩

theorem hasUniformSimpleRootBound_union {W : (Fin (r + 1) → ℂ) → G → ℂ}
    {S T : Set (Fin (r + 1) → ℂ)} (hS : HasUniformSimpleRootBound S W)
    (hT : HasUniformSimpleRootBound T W) : HasUniformSimpleRootBound (S ∪ T) W := by
  obtain ⟨N₁, h₁⟩ := hS
  obtain ⟨N₂, h₂⟩ := hT
  refine ⟨max N₁ N₂, fun J => ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁ J
  obtain ⟨C₂, hC₂, hb₂⟩ := h₂ J
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun q hq h => ?_⟩
  have hsum : 0 ≤ ∑ i, |alpha h i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hexp (N' : ℕ) (hN' : N' ≤ max N₁ N₂) :
      Real.exp ((N' : ℝ) * (∑ i, |alpha h i|) - (J : ℝ) * rootPos (alpha h)) ≤
        Real.exp (((max N₁ N₂ : ℕ) : ℝ) * (∑ i, |alpha h i|) - (J : ℝ) * rootPos (alpha h)) := by
    apply Real.exp_le_exp.mpr
    have : (N' : ℝ) ≤ ((max N₁ N₂ : ℕ) : ℝ) := by exact_mod_cast hN'
    nlinarith
  rcases hq with hq | hq
  · calc ‖W q h‖ ≤ C₁ * Real.exp ((N₁ : ℝ) * (∑ i, |alpha h i|) - (J : ℝ) * rootPos (alpha h)) :=
          hb₁ q hq h
      _ ≤ max C₁ C₂ * Real.exp (((max N₁ N₂ : ℕ) : ℝ) * (∑ i, |alpha h i|) -
          (J : ℝ) * rootPos (alpha h)) :=
          mul_le_mul (le_max_left _ _) (hexp N₁ (le_max_left _ _)) (Real.exp_pos _).le
            (le_max_of_le_left hC₁)
  · calc ‖W q h‖ ≤ C₂ * Real.exp ((N₂ : ℝ) * (∑ i, |alpha h i|) - (J : ℝ) * rootPos (alpha h)) :=
          hb₂ q hq h
      _ ≤ max C₁ C₂ * Real.exp (((max N₁ N₂ : ℕ) : ℝ) * (∑ i, |alpha h i|) -
          (J : ℝ) * rootPos (alpha h)) :=
          mul_le_mul (le_max_right _ _) (hexp N₂ (le_max_right _ _)) (Real.exp_pos _).le
            (le_max_of_le_left hC₁)

/-- A family with uniform logarithmic bounds near every point of a compact set has them on the
whole set. -/
theorem hasUniformSimpleRootBound_of_isCompact {W : (Fin (r + 1) → ℂ) → G → ℂ}
    {Q : Set (Fin (r + 1) → ℂ)} (hQ : IsCompact Q)
    (hloc : ∀ p, ∃ δ : ℝ, 0 < δ ∧ HasUniformSimpleRootBound (Metric.ball p δ) W) :
    HasUniformSimpleRootBound Q W := by
  refine hQ.induction_on hasUniformSimpleRootBound_empty (fun S T hST hT => hasUniformSimpleRootBound_mono hST hT)
    (fun S T hS hT => hasUniformSimpleRootBound_union hS hT) fun p _ => ?_
  obtain ⟨δ, hδ, hB⟩ := hloc p
  exact ⟨Metric.ball p δ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hδ), hB⟩

/-- Uniform logarithmic bounds give a polynomial height bound uniform on the set. -/
theorem exists_uniform_height_bound_of_uniformGauge {W : (Fin (r + 1) → ℂ) → G → ℂ}
    {Q : Set (Fin (r + 1) → ℂ)}
    (hW : HasUniformSimpleRootBound Q W) :
    ∃ (C : ℝ) (M : ℕ), ∀ q ∈ Q, ∀ g, ‖W q g‖ ≤ C * complexMatrixHeight g ^ M := by
  obtain ⟨N, hN⟩ := hW
  have hbdd (g : G) : BddAbove (Set.range fun q : Q => ‖W q g‖) := by
    obtain ⟨C, _, hb⟩ := hN 0
    exact ⟨_, by rintro _ ⟨q, rfl⟩; exact hb q q.2 g⟩
  let W' : Unit → G → ℂ := fun _ g => ((⨆ q : Q, ‖W q g‖ : ℝ) : ℂ)
  have hW' : HasUniformSimpleRootBound (Set.univ : Set Unit) W' := by
    refine ⟨N, fun J => ?_⟩
    obtain ⟨C, hC, hb⟩ := hN J
    refine ⟨C, hC, fun _ _ h => ?_⟩
    have hnonneg : 0 ≤ ⨆ q : Q, ‖W q h‖ := Real.iSup_nonneg fun q => norm_nonneg _
    change ‖((⨆ q : Q, ‖W q h‖ : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    exact Real.iSup_le (fun q => hb q q.2 h) (mul_nonneg hC (Real.exp_pos _).le)
  obtain ⟨C, M, hCM⟩ := exists_height_bound_of_uniformGauge hW' (Set.mem_univ ())
  refine ⟨C, M, fun q hq g => ?_⟩
  have hnonneg : 0 ≤ ⨆ q : Q, ‖W q g‖ := Real.iSup_nonneg fun q => norm_nonneg _
  have h := hCM g
  change ‖((⨆ q : Q, ‖W q g‖ : ℝ) : ℂ)‖ ≤ _ at h
  rw [Complex.norm_real, Real.norm_of_nonneg hnonneg] at h
  exact (le_ciSup (hbdd g) ⟨q, hq⟩).trans h

/-- The canonical family has a polynomial height bound uniform for exponents in a compact set. -/
theorem exists_uniform_height_bound (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) (l : L)
    {φ : U → ℂ} (hφ : IsCompactProfile l φ) {Q : Set P} (hQ : IsCompact Q) :
    ∃ (C : ℝ) (M : ℕ), ∀ q ∈ Q, ∀ g,
      ‖canonicalJacquetFamily μ a l φ hφ q g‖ ≤ C * complexMatrixHeight g ^ M :=
  exists_uniform_height_bound_of_uniformGauge
    (hasUniformSimpleRootBound_of_isCompact hQ (canonicalJacquetFamily_properties μ a l φ hφ).2.2.1)

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockProfiles
