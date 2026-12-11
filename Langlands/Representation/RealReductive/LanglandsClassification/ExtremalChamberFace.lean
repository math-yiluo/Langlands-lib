import Langlands.Representation.RealReductive.ChamberPointStandardFace
import Langlands.Representation.RealReductive.ChamberPointRootKernel
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual
import Langlands.Representation.RealReductive.LanglandsClassification.SplitCoinvariantCharactersInStages
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! # The extremal face of a finite set of normalized exponents -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

private theorem exists_pos_translate_closedChamber {H T : P₀.splitPart}
    (hH : H ∈ P₀.closedPositiveChamber)
    (hT : ∀ α ∈ P₀.positiveRoots, α H = 0 → 0 ≤ α T) :
    ∃ t : ℝ, 0 < t ∧ H + t • T ∈ P₀.closedPositiveChamber := by
  let l := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  have hPos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  have hVal (α : Module.Dual ℝ P₀.splitPart) (t : ℝ) :
      α (H + t • T) = α H + t * α T := by
    rw [map_add, map_smul, smul_eq_mul]
  have hRoot (α : Module.Dual ℝ P₀.splitPart) (hα : α ∈ P₀.positiveRoots) :
      ∀ᶠ t in l, 0 ≤ α (H + t • T) := by
    rcases (hH α hα).eq_or_lt with hz | hp
    · filter_upwards [hPos] with t ht
      rw [hVal, ← hz, zero_add]
      exact mul_nonneg ht.le (hT α hα hz.symm)
    · have hOpen : IsOpen {t : ℝ | 0 < α H + t * α T} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      have hNhd := hOpen.mem_nhds (show (0 : ℝ) ∈ {t : ℝ | 0 < α H + t * α T} by simpa using hp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hNhd] with t ht
      rw [hVal]
      exact (show 0 < α H + t * α T from ht).le
  have hAll := (eventually_all_finite P₀.positiveRoots_finite).mpr hRoot
  exact (hPos.and hAll).exists

@[reducible] private def splitTraceCore : InnerProductSpace.Core ℝ P₀.splitPart where
  inner H A := P₀.splitTraceForm H A
  conj_inner_symm H A := traceForm_comm (A : 𝔸) (H : 𝔸)
  re_inner_nonneg H := by
    by_cases h : H = 0
    · subst H
      change 0 ≤ P₀.splitTraceForm 0 0
      simp
    · exact (P₀.traceForm_self_pos_of_mem H.prop (fun e => h (Subtype.ext e))).le
  add_left H A B := by
    change P₀.splitTraceForm (H + A) B =
      P₀.splitTraceForm H B + P₀.splitTraceForm A B
    rw [map_add, LinearMap.add_apply]
  smul_left H A t := by
    change P₀.splitTraceForm (t • H) A = t * P₀.splitTraceForm H A
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  definite H hH := by
    by_contra hn
    exact (P₀.traceForm_self_pos_of_mem H.prop (fun e => hn (Subtype.ext e))).ne' hH

set_option maxHeartbeats 800000 in
private theorem exists_extremalProjection (s : Finset P₀.ComplexDual) (hs : s.Nonempty) :
    ∃ ν ∈ s, ∃ H ∈ P₀.closedPositiveChamber,
      (∀ A : P₀.splitPart,
        (∀ α ∈ P₀.positiveRoots, α H = 0 → 0 ≤ α A) →
        ∀ ξ ∈ s, (ξ H).re = (ν H).re →
          0 ≤ (ξ A).re + traceForm (H : 𝔸) (A : 𝔸)) := by
  classical
  let core := P₀.splitTraceCore
  let normed : NormedAddCommGroup P₀.splitPart := core.toNormedAddCommGroup
  let : TopologicalSpace P₀.splitPart :=
    normed.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ P₀.splitPart from inferInstance)
  let C := P₀.closedPositiveChamber
  have hZero : (0 : P₀.splitPart) ∈ C := by
    intro α _
    rw [map_zero]
  have hConvex : Convex ℝ C := by
    intro H hH T hT a b ha hb _ α hα
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hH α hα)) (mul_nonneg hb (hT α hα))
  have hClosed : IsClosed C := by
    have hC : C = ⋂ α : P₀.positiveRoots, {H : P₀.splitPart | 0 ≤ (α : Module.Dual ℝ P₀.splitPart) H} := by
      ext H
      simp [C, closedPositiveChamber]
    rw [hC]
    exact isClosed_iInter fun α => isClosed_le continuous_const α.val.continuous_of_finiteDimensional
  have hDual (ξ : P₀.ComplexDual) : ∃ T : P₀.splitPart, ∀ A : P₀.splitPart,
      traceForm (T : 𝔸) (A : 𝔸) = -(ξ A).re := by
    exact P₀.exists_isTraceDual_of_linearForm (-(Complex.reLm.comp (show P₀.splitPart →ₗ[ℝ] ℂ from ξ)))
  choose D hD using hDual
  have hProj (ξ : P₀.ComplexDual) : ∃ H ∈ C,
      ‖D ξ - H‖ = ⨅ A : C, ‖D ξ - A‖ :=
    exists_norm_eq_iInf_of_complete_convex ⟨0, hZero⟩ hClosed.isComplete hConvex (D ξ)
  choose p hp hMinDist using hProj
  let F (ξ : P₀.ComplexDual) (H : P₀.splitPart) :=
    -(2 * (ξ H).re) - traceForm (H : 𝔸) (H : 𝔸)
  have hSq (ξ : P₀.ComplexDual) (H : P₀.splitPart) :
      ‖D ξ - H‖ ^ 2 = ‖D ξ‖ ^ 2 - F ξ H := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq H]
    change ‖D ξ‖ ^ 2 - 2 * traceForm (D ξ : 𝔸) (H : 𝔸) +
        traceForm (H : 𝔸) (H : 𝔸) = _
    rw [hD]
    dsimp [F]
    ring
  have hDist (ξ : P₀.ComplexDual) (A : P₀.splitPart) (hA : A ∈ C) :
      ‖D ξ - p ξ‖ ≤ ‖D ξ - A‖ := by
    have hBdd : BddBelow (Set.range (fun B : C => ‖D ξ - (B : P₀.splitPart)‖)) :=
      ⟨0, by rintro _ ⟨B, rfl⟩; exact norm_nonneg _⟩
    rw [hMinDist ξ]
    exact ciInf_le hBdd (⟨A, hA⟩ : C)
  obtain ⟨ν, hν, hmax⟩ := s.exists_max_image (fun ξ => F ξ (p ξ)) hs
  let H := p ν
  have hH : H ∈ C := hp ν
  have hMax (ξ : P₀.ComplexDual) (hξ : ξ ∈ s) (A : P₀.splitPart) (hA : A ∈ C) :
      F ξ A ≤ F ν H := by
    have hn := pow_le_pow_left₀ (norm_nonneg _) (hDist ξ A hA) 2
    rw [hSq, hSq] at hn
    exact (sub_le_sub_iff_left _ |>.mp hn).trans (hmax ξ hξ)
  refine ⟨ν, hν, H, hH, fun A hA ξ hξ hEq => ?_⟩
  have hF : F ξ H = F ν H := by simp [F, hEq]
  have hDistH : ‖D ξ - H‖ = ⨅ B : C, ‖D ξ - B‖ := by
    rw [← hMinDist ξ]
    refine le_antisymm ?_ (hDist ξ H hH)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hSq, hSq, hF]
    exact sub_le_sub_left (hMax ξ hξ (p ξ) (hp ξ)) _
  obtain ⟨t, ht, hTranslate⟩ := P₀.exists_pos_translate_closedChamber hH hA
  have h := (norm_eq_iInf_iff_real_inner_le_zero hConvex hH).mp hDistH
    (H + t • A) hTranslate
  rw [add_sub_cancel_left] at h
  change traceForm ((D ξ : 𝔸) - H) (t • (A : 𝔸)) ≤ 0 at h
  rw [traceForm_smul_right, traceForm_sub_left, hD] at h
  have hNonpos := nonpos_of_mul_nonpos_right h ht
  linarith only [hNonpos]

/-- A finite nonempty set of normalized exponents admits a standard face on
which one exponent has negative trace dual in the open chamber. Every
exponent with the same restriction has nonnegative real part on the closed
positive chamber of the complementary zero Levi. -/
def ExtremalChamberFaceStatement : Prop :=
  ∀ (hMin : P₀.IsMinimal) (s : Finset P₀.ComplexDual), s.Nonempty →
    ∃ ν ∈ s, ∃ (H : P₀.splitPart) (hH : H ∈ P₀.closedPositiveChamber),
      let P := P₀.chamberPointParabolic hMin H
      let hFace := P₀.chamberPointStandardFace hMin hH
      let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
      (∀ A : P.splitPart, (hFace.restrictExponent ν A).re = -traceForm (H : 𝔸) (A : 𝔸)) ∧
      ∀ (μ : L.ComplexDual), hFace.joinExponents hMin (hFace.restrictExponent ν) μ ∈ s →
        ∀ B ∈ L.closedPositiveChamber, 0 ≤ (μ B).re

set_option maxHeartbeats 600000 in
theorem extremalChamberFace : P₀.ExtremalChamberFaceStatement := by
  intro hMin s hs
  obtain ⟨ν, hν, H, hH, hMax⟩ := P₀.exists_extremalProjection s hs
  refine ⟨ν, hν, H, hH, ?_, ?_⟩
  · intro A
    let P := P₀.chamberPointParabolic hMin H
    let hFace := P₀.chamberPointStandardFace hMin hH
    let T := hFace.inclusion A
    have hVan := (chamberPointRootKernel P₀ hMin H T).mp A.prop
    have hp := hMax T (fun α hα hαH => (hVan α hα hαH).ge) ν hν rfl
    change 0 ≤ (ν T).re + traceForm (H : 𝔸) (A : 𝔸) at hp
    have hn := hMax (-T) (fun α hα hαH => by rw [map_neg, hVan α hα hαH, neg_zero]) ν hν rfl
    rw [map_neg, Complex.neg_re] at hn
    change -(ν T).re + traceForm (H : 𝔸) (-(A : 𝔸)) ≥ 0 at hn
    have hNeg : traceForm (H : 𝔸) (-(A : 𝔸)) = -traceForm (H : 𝔸) (A : 𝔸) := by
      change P₀.splitTraceForm H (-T) = -P₀.splitTraceForm H T
      exact map_neg (P₀.splitTraceForm H) T
    rw [hNeg] at hn
    change (ν T).re = -traceForm (H : 𝔸) (A : 𝔸)
    linarith only [hp, hn]
  · intro μ hμ B hB
    let P := P₀.chamberPointParabolic hMin H
    let hFace := P₀.chamberPointStandardFace hMin hH
    let π := P₀.zeroLeviSplitProjection P hMin hFace.splitPart_le
    let ξ := hFace.joinExponents hMin (hFace.restrictExponent ν) μ
    let T : P₀.splitPart := ⟨B, B.prop.1⟩
    have hProjB : P.splitProj (B : 𝔸) = 0 := LinearMap.mem_ker.mp B.prop.2
    have hZero : hFace.splitProjection T = 0 := Subtype.ext hProjB
    have hT : π T = B := by
      apply Subtype.ext
      change (B : 𝔸) - P.splitProj B = B
      rw [hProjB, sub_zero]
    have hξH : (ξ H).re = (ν H).re := by
      have hProjH : P.splitProj (H : 𝔸) = H := P.splitProj_of_mem P.regular_mem
      have hH' : hFace.inclusion (hFace.splitProjection H) = H := Subtype.ext hProjH
      have hπH : π H = 0 := by
        apply Subtype.ext
        change (H : 𝔸) - P.splitProj H = 0
        rw [hProjH, sub_self]
      change (ν (hFace.inclusion (hFace.splitProjection H)) + μ (π H)).re = (ν H).re
      rw [hH', hπH, map_zero, add_zero]
    have hDir (α : Module.Dual ℝ P₀.splitPart) (hα : α ∈ P₀.positiveRoots)
        (hαH : α H = 0) : 0 ≤ α T := by
      obtain ⟨β, hβ, hLift⟩ := (zeroLeviMinimalPositiveRoots P₀ P hMin hFace.splitPart_le α).mp
        ⟨hα, hαH⟩
      rw [← hLift, LinearMap.comp_apply, show π T = B from hT]
      exact hB β hβ
    have hTr := P.involutionTraceForm_sub_splitProj (B : 𝔸) P.regular_mem
    rw [hProjB, sub_zero, involutionTraceForm_comm, P.involutionTraceForm_of_split _ P.regular_mem,
      traceForm_comm] at hTr
    change 2 * traceForm (H : 𝔸) (B : 𝔸) = 0 at hTr
    have hNonneg := hMax T hDir ξ hμ hξH
    change 0 ≤ (ν (hFace.inclusion (hFace.splitProjection T)) + μ (π T)).re +
      traceForm (H : 𝔸) (B : 𝔸) at hNonneg
    rw [hZero, map_zero, map_zero, zero_add, show traceForm (H : 𝔸) (B : 𝔸) = 0 by linarith, hT,
      add_zero] at hNonneg
    exact hNonneg

end Langlands.RealReductive.ParabolicPair
