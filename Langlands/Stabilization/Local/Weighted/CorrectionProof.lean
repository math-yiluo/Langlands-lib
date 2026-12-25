import Langlands.Stabilization.Local.Weighted.CorrectionStatement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The correction family laws

Proof of `CorrectionFamilyLaws`: regrouping of Arthur's double product, the comparison
`r = c r^Art`, the normalization at zero and the `(G, M)`-family conditions under the
root-line hypotheses. -/

noncomputable section
open Classical
open scoped RealInnerProductSpace ContDiff
open Langlands.GMFamily

universe u

namespace Langlands.Stabilization.Local.Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (a : Submodule ℝ E)

/-- Restriction to `a` commutes with real scalars. -/
theorem restrictedRoot_smul (c : ℝ) (x : E) :
    restrictedRoot a (c • x) = c • restrictedRoot a x :=
  map_smul a.orthogonalProjectionOnto c x

omit [FiniteDimensional ℝ E] in
/-- A root factor is multiplicative in the coefficient map. -/
theorem rootCorrection_add (ρ σ : a → a) (b : a → ℝ) (α : a) (Λ : StrongDual ℝ a) :
    rootCorrection a (ρ + σ) b α Λ = rootCorrection a ρ b α Λ * rootCorrection a σ b α Λ := by
  simp only [rootCorrection, Pi.add_apply, map_add, Complex.ofReal_add, add_mul,
    Complex.exp_add]

/-- The chamber product is multiplicative in the coefficient map. -/
theorem correctionFamily_add (ρ σ : a → a) (b : a → ℝ) (S : Finset E) (Λ : StrongDual ℝ a) :
    correctionFamily a (ρ + σ) b S Λ =
      correctionFamily a ρ b S Λ * correctionFamily a σ b S Λ := by
  simp only [correctionFamily, rootCorrection_add, Finset.prod_mul_distrib]

/-- Arthur's double product is the single product for the projected sum of
`ρArt β • coroot β`. -/
theorem arthurCorrectionFamily_eq (indiv : Finset E) (ρArt : E → ℝ) (coroot : E → E)
    (b : a → ℝ) :
    arthurCorrectionFamily a indiv ρArt coroot b =
      correctionFamily a (projectedRho a indiv (fun β => ρArt β • coroot β)) b := by
  funext S Λ
  refine Finset.prod_congr rfl fun α _ => ?_
  simp only [rootCorrection, projectedRho, restrictedRoot_smul, map_sum, Complex.ofReal_sum,
    Finset.sum_mul, Complex.exp_sum]

/-- Every chamber product equals `1` at the zero parameter. -/
theorem correctionFamily_zero (ρ : a → a) (b : a → ℝ) (S : Finset E) :
    correctionFamily a ρ b S 0 = 1 := by
  simp [correctionFamily, rootCorrection]

/-- A chamber product is smooth in the real parameter. -/
theorem contDiff_correctionFamily (ρ : a → a) (b : a → ℝ) (S : Finset E) :
    ContDiff ℝ ∞ (correctionFamily a ρ b S) := by
  unfold correctionFamily
  refine contDiff_prod fun α _ => ?_
  unfold rootCorrection
  have hl : ContDiff ℝ ∞ (fun Λ : StrongDual ℝ a => ((2 : ℝ)⁻¹ • Λ) (ρ α)) :=
    (contDiff_id.const_smul ((2 : ℝ)⁻¹)).clm_apply contDiff_const
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hl).mul contDiff_const)

/-- A root of a chamber of `a` has nonzero restriction to `a`. -/
theorem restrictedRoot_ne_zero_of_mem_parabolics {R S : Finset E} (hS : S ∈ parabolics R a)
    {β : E} (hβ : β ∈ S) : restrictedRoot a β ≠ 0 := by
  obtain ⟨-, h, hh, rfl⟩ := Finset.mem_filter.1 hS
  have hpos : 0 < ⟪β, h⟫ := (Finset.mem_filter.1 hβ).2
  intro h0
  have hin := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := a) ⟨h, hh.1⟩ β
  rw [Submodule.coe_inner] at hin
  change ⟪((restrictedRoot a β : a) : E), h⟫ = ⟪β, h⟫ at hin
  rw [h0] at hin
  simp only [Submodule.coe_zero, inner_zero_left] at hin
  exact hpos.ne hin

/-- A chamber of `a` consists of roots. -/
theorem subset_of_mem_parabolics {R S : Finset E} (hS : S ∈ parabolics R a) : S ⊆ R :=
  Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1

/-- The wall condition: if the coefficient of every nonzero restricted root lies on its
root line, then the chamber products of two adjacent chambers agree on the wall. -/
theorem correctionFamily_eq_of_isAdjacentAlong {R : Finset E} (ρ : a → a) (b : a → ℝ)
    (hρ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α)
    {S S' : Finset E} (hS : S ∈ parabolics R a) (hS' : S' ∈ parabolics R a) {v : a}
    (hadj : IsAdjacentAlong R a S S' v) {Λ : StrongDual ℝ a} (hΛ : Λ v = 0) :
    correctionFamily a ρ b S Λ = correctionFamily a ρ b S' Λ := by
  have hone : ∀ T ∈ parabolics R a, ∀ α ∈ restrictedRoots a T,
      rootCorrection a ρ b α ((2 : ℝ)⁻¹ • Λ) ≠ 1 → ∀ t : ℝ, α ≠ t • v := by
    intro T hT α hα hne t hαt
    apply hne
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hα
    obtain ⟨s, hs⟩ := hρ _ (Finset.mem_image_of_mem _ (subset_of_mem_parabolics a hT hβ))
      (restrictedRoot_ne_zero_of_mem_parabolics a hT hβ)
    rw [rootCorrection, hs, hαt]
    simp [hΛ]
  have hfilter : ∀ T ∈ parabolics R a, correctionFamily a ρ b T Λ =
      ∏ α ∈ restrictedRoots a T with ∀ t : ℝ, α ≠ t • v,
        rootCorrection a ρ b α ((2 : ℝ)⁻¹ • Λ) :=
    fun T hT => (Finset.prod_filter_of_ne (hone T hT)).symm
  rw [hfilter S hS, hfilter S' hS']
  congr 1
  ext α
  simp only [Finset.mem_filter, restrictedRoots, Finset.mem_image]
  constructor
  · rintro ⟨⟨β, hβ, rfl⟩, hp⟩
    exact ⟨⟨β, (hadj.2.2 β (subset_of_mem_parabolics a hS hβ) hp).1 hβ, rfl⟩, hp⟩
  · rintro ⟨⟨β, hβ, rfl⟩, hp⟩
    exact ⟨⟨β, (hadj.2.2 β (subset_of_mem_parabolics a hS' hβ) hp).2 hβ, rfl⟩, hp⟩

/-- Under the root-line hypothesis the chamber products form a `(G, M)`-family. -/
theorem isFamily_correctionFamily {R : Finset E} (ρ : a → a) (b : a → ℝ)
    (hρ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α) :
    IsFamily R a (correctionFamily a ρ b) :=
  ⟨fun S _ => contDiff_correctionFamily a ρ b S,
    fun _ hS _ hS' _ hadj _ hΛ => correctionFamily_eq_of_isAdjacentAlong a ρ b hρ hS hS' hadj hΛ⟩

/-- **The correction family laws** (MW II.1.5, pp. 194–195). -/
theorem correctionFamilyLaws : CorrectionFamilyLaws.{u} := by
  intro E _ _ _ R a roots indiv ρη ρArt coroot b
  have hArt := arthurCorrectionFamily_eq a indiv ρArt coroot b
  refine ⟨hArt, ?_, ?_, ?_⟩
  · funext S Λ
    rw [hArt]
    simp only [familyMul, comparisonFamily, ← correctionFamily_add, sub_add_cancel]
  · intro S
    refine ⟨correctionFamily_zero a _ b S, ?_, correctionFamily_zero a _ b S⟩
    rw [hArt]
    exact correctionFamily_zero a _ b S
  · intro hρ hρ₀
    refine ⟨isFamily_correctionFamily a _ b hρ, ?_, isFamily_correctionFamily a _ b ?_⟩
    · rw [hArt]
      exact isFamily_correctionFamily a _ b hρ₀
    · intro α hα hα0
      obtain ⟨t, ht⟩ := hρ α hα hα0
      obtain ⟨t₀, ht₀⟩ := hρ₀ α hα hα0
      exact ⟨t - t₀, by rw [Pi.sub_apply, ht, ht₀, sub_smul]⟩

end Langlands.Stabilization.Local.Weighted
