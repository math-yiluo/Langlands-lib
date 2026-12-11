import Langlands.Representation.RealReductive.LanglandsClassification.ExtremalChamberFace
import Mathlib.Data.Nat.Find

/-! # The standard face for nonnegative normalized exponents -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open private exists_pos_translate_closedChamber from
  Langlands.Representation.RealReductive.LanglandsClassification.ExtremalChamberFace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

private theorem exists_maximal_chamber_support (s : Set P₀.ComplexDual) (hs : s.Nonempty) :
    ∃ (H : P₀.splitPart) (ν : P₀.ComplexDual),
      ν ∈ s ∧ H ∈ P₀.closedPositiveChamber ∧ (ν H).re = 0 ∧
      ∀ (W : P₀.splitPart) (ξ : P₀.ComplexDual), ξ ∈ s →
        W ∈ P₀.closedPositiveChamber → (ξ W).re = 0 →
        (∀ α ∈ P₀.positiveRoots, 0 < α H → 0 < α W) →
        ∀ α ∈ P₀.positiveRoots, α H = 0 → α W = 0 := by
  classical
  let roots := P₀.positiveRoots_finite.toFinset
  let support (H : P₀.splitPart) := roots.filter (fun α => 0 < α H)
  have memSupport {H : P₀.splitPart} {α : Module.Dual ℝ P₀.splitPart} :
      α ∈ support H ↔ α ∈ P₀.positiveRoots ∧ 0 < α H := by
    simp only [support, roots, Finset.mem_filter, Set.Finite.mem_toFinset]
  let Good (n : ℕ) :=
    ∃ (H : P₀.splitPart) (ν : P₀.ComplexDual), ν ∈ s ∧
      H ∈ P₀.closedPositiveChamber ∧ (ν H).re = 0 ∧ (support H).card = n
  have hZero : Good 0 := by
    obtain ⟨ν, hν⟩ := hs
    exact ⟨0, ν, hν, fun _ _ => by simp, by simp, by simp [support]⟩
  obtain ⟨H, ν, hν, hH, hνH, hCard⟩ :=
    Nat.findGreatest_spec (P := Good) (Nat.zero_le roots.card) hZero
  refine ⟨H, ν, hν, hH, hνH, fun W ξ hξ hW hξW hPositive α hα hαH => ?_⟩
  have hSub : support H ⊆ support W := by
    intro β hβ
    obtain ⟨hRoot, hPos⟩ := memSupport.mp hβ
    exact memSupport.mpr ⟨hRoot, hPositive β hRoot hPos⟩
  have hMax : (support W).card ≤ (support H).card := by
    rw [hCard]
    exact Nat.le_findGreatest (Finset.card_filter_le roots _)
      ⟨W, ξ, hξ, hW, hξW, rfl⟩
  rcases (hW α hα).eq_or_lt with h | h
  · exact h.symm
  · have hMem := (memSupport (H := W)).mpr ⟨hα, h⟩
    rw [← Finset.eq_of_subset_of_card_le hSub hMax] at hMem
    exact ((memSupport.mp hMem).2.ne' hαH).elim

private theorem real_nonneg_on_chamber_direction {ν : P₀.ComplexDual}
    (hν : ∀ H ∈ P₀.closedPositiveChamber, 0 ≤ (ν H).re)
    {H T : P₀.splitPart} (hH : H ∈ P₀.closedPositiveChamber) (hνH : (ν H).re = 0)
    (hT : ∀ α ∈ P₀.positiveRoots, α H = 0 → 0 ≤ α T) :
    0 ≤ (ν T).re := by
  obtain ⟨t, ht, htC⟩ := exists_pos_translate_closedChamber P₀ hH hT
  have h := hν _ htC
  rw [map_add, Complex.add_re, hνH, zero_add, map_smul, Complex.smul_re, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h ht

/-- Nonnegative normalized exponents admit a standard face with imaginary
split character and strictly positive complementary exponents. -/
def TemperedChamberFaceStatement : Prop :=
  ∀ (hMin : P₀.IsMinimal) (s : Set P₀.ComplexDual), s.Nonempty →
    (∀ ν ∈ s, ∀ T ∈ P₀.closedPositiveChamber, 0 ≤ (ν T).re) →
    ∃ ν ∈ s, ∃ (H : P₀.splitPart) (hH : H ∈ P₀.closedPositiveChamber),
      let P := P₀.chamberPointParabolic hMin H
      let hFace := P₀.chamberPointStandardFace hMin hH
      let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
      (∀ A : P.splitPart, (hFace.restrictExponent ν A).re = 0) ∧
      ∀ μ : L.ComplexDual, hFace.joinExponents hMin (hFace.restrictExponent ν) μ ∈ s →
        ∀ B ∈ L.closedPositiveChamber, B ≠ 0 → 0 < (μ B).re

set_option maxHeartbeats 600000 in
theorem temperedChamberFace : P₀.TemperedChamberFaceStatement := by
  intro hMin s hs hNonneg
  obtain ⟨H, ν, hν, hH, hνH, hSupport⟩ := P₀.exists_maximal_chamber_support s hs
  let P := P₀.chamberPointParabolic hMin H
  let hFace := P₀.chamberPointStandardFace hMin hH
  let π := P₀.zeroLeviSplitProjection P hMin hFace.splitPart_le
  have hImaginary (A : P.splitPart) : (hFace.restrictExponent ν A).re = 0 := by
    let T := hFace.inclusion A
    have hVan := (chamberPointRootKernel P₀ hMin H T).mp A.prop
    have hPos := P₀.real_nonneg_on_chamber_direction (hNonneg ν hν) hH hνH
      (T := T) (fun α hα hz => (hVan α hα hz).ge)
    have hNeg := P₀.real_nonneg_on_chamber_direction (hNonneg ν hν) hH hνH
      (T := -T) (fun α hα hz => by rw [map_neg, hVan α hα hz, neg_zero])
    rw [map_neg, Complex.neg_re] at hNeg
    exact le_antisymm (nonpos_of_neg_nonneg hNeg) hPos
  refine ⟨ν, hν, H, hH, hImaginary, fun μ hμ B hB hBne => ?_⟩
  let ξ := hFace.joinExponents hMin (hFace.restrictExponent ν) μ
  let T : P₀.splitPart := ⟨B, B.prop.1⟩
  have hProjB : P.splitProj (B : 𝔸) = 0 := LinearMap.mem_ker.mp B.prop.2
  have hπT : π T = B := by
    apply Subtype.ext
    change (B : 𝔸) - P.splitProj B = B
    rw [hProjB, sub_zero]
  have hπH : π H = 0 := by
    apply Subtype.ext
    change (H : 𝔸) - P.splitProj H = 0
    have hReg : (H : 𝔸) ∈ P.splitPart := P.regular_mem
    rw [P.splitProj_of_mem hReg, sub_self]
  have hEval (A : P₀.splitPart) : (ξ A).re = (μ (π A)).re := by
    change (hFace.restrictExponent ν (hFace.splitProjection A) + μ (π A)).re = _
    rw [Complex.add_re, hImaginary, zero_add]
  have hξH : (ξ H).re = 0 := by rw [hEval, hπH, map_zero, Complex.zero_re]
  have hξT : (ξ T).re = (μ B).re := by rw [hEval, hπT]
  have hDir (α : Module.Dual ℝ P₀.splitPart) (hα : α ∈ P₀.positiveRoots)
      (hαH : α H = 0) : 0 ≤ α T := by
    obtain ⟨β, hβ, hLift⟩ := (zeroLeviMinimalPositiveRoots P₀ P hMin hFace.splitPart_le α).mp
      ⟨hα, hαH⟩
    rw [← hLift, LinearMap.comp_apply, show π T = B from hπT]
    exact hB β hβ
  have hReal := P₀.real_nonneg_on_chamber_direction (hNonneg ξ hμ) hH hξH hDir
  rw [hξT] at hReal
  apply lt_of_le_of_ne hReal
  intro hZero
  obtain ⟨t, ht, htC⟩ := exists_pos_translate_closedChamber P₀ hH hDir
  let W := H + (t / 2) • T
  have hRootW (α : Module.Dual ℝ P₀.splitPart) :
      α W = (α H + α (H + t • T)) / 2 := by
    simp only [W, map_add, map_smul, smul_eq_mul]
    ring
  have hW : W ∈ P₀.closedPositiveChamber := by
    intro α hα
    rw [hRootW]
    exact div_nonneg (add_nonneg (hH α hα) (htC α hα)) (by norm_num)
  have hξW : (ξ W).re = 0 := by
    change (ξ (H + (t / 2) • T)).re = _
    rw [map_add, Complex.add_re, hξH, zero_add, map_smul, Complex.smul_re, smul_eq_mul,
      hξT, ← hZero, mul_zero]
  have hOld (α : Module.Dual ℝ P₀.splitPart) (hα : α ∈ P₀.positiveRoots)
      (hαH : 0 < α H) : 0 < α W := by
    rw [hRootW]
    exact div_pos (add_pos_of_pos_of_nonneg hαH (htC α hα)) (by norm_num)
  have hVanT (α : Module.Dual ℝ P₀.splitPart) (hα : α ∈ P₀.positiveRoots)
      (hαH : α H = 0) : α T = 0 := by
    have hαW := hSupport W ξ hμ hW hξW hOld α hα hαH
    simp only [hRootW, map_add, map_smul, smul_eq_mul, hαH, zero_add] at hαW
    have hProd : t * α T = 0 := by linarith only [hαW]
    exact (mul_eq_zero.mp hProd).resolve_left ht.ne'
  have hSplitB := (chamberPointRootKernel P₀ hMin H T).mpr hVanT
  have hFix := P.splitProj_of_mem hSplitB
  rw [show (T : 𝔸) = (B : 𝔸) from rfl, hProjB] at hFix
  exact hBne (Subtype.ext hFix.symm)

end Langlands.RealReductive.ParabolicPair
