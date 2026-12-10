import Langlands.Representation.RealReductive.LanglandsClassification.HermitianPairingSmallestSubmodule
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs
import Langlands.Representation.RealReductive.LanglandsClassification.NormalizedInductionHermitianPairing
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-!
# Irreducible submodules of opposite induction

For open-chamber Langlands data, an irreducible submodule of the opposite
induction is the irreducible quotient of the original induction.
-/

noncomputable section

set_option autoImplicit false

open scoped ComplexConjugate

namespace Langlands.RealReductive

open Langlands.Archimedean

open private isUnitary_of_temperedInducing from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Passing to the opposite chamber and the Hermitian dual exponent preserves
the Langlands data condition. -/
theorem ParabolicPair.isLanglandsData_opposite_hermitianDual (P : ParabolicPair R)
    {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (hData : IsLanglandsData P σ ν) :
    IsLanglandsData P.opposite σ (P.hermitianDualExponent ν) := by
  refine ⟨hData.1, ?_⟩
  intro α hα H hH
  change Module.Dual ℝ P.splitPart at α
  change ↥P.splitPart at H
  change P.IsRoot α ∧ 0 < α (-P.regularElement) at hα
  have hPositive : -α ∈ P.positiveRoots := by
    refine ⟨P.isRoot_neg hα.1, ?_⟩
    change 0 < -(α P.regularElement)
    rw [← α.map_neg]
    exact hα.2
  have hTraceDual : P.IsTraceDual (-α) (-H) := by
    intro H'
    have hTrace : traceForm (H : 𝔸) (H' : 𝔸) = α H' := hH H'
    change traceForm (-(H : 𝔸)) (H' : 𝔸) = -α H'
    have hNeg := traceForm_smul_left (-1 : ℝ) (H : 𝔸) (H' : 𝔸)
    simpa only [neg_smul, one_smul, neg_mul, one_mul, hTrace] using hNeg
  change 0 < (P.hermitianDualExponent ν H).re
  rw [P.hermitianDualExponent_apply, Complex.neg_re, Complex.conj_re]
  have hPos := hData.2 (-α) hPositive (-H) hTraceDual
  change 0 < ((show P.splitPart →ₗ[ℝ] ℂ from ν) (-H)).re at hPos
  rwa [LinearMap.map_neg, Complex.neg_re] at hPos

private def intertwinerRange {X : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R}
    {f : X.Space →ₗ[ℂ] Y.Space} (hf : X.IsIntertwiner Y f) :
    GKStableSubspaces Y.compactAction Y.lieAction :=
  ⟨LinearMap.range f, ⟨fun k _ ⟨x, hx⟩ => ⟨X.compactAction k x, (hf.1 k x).trans (congrArg _ hx)⟩,
    fun Z _ ⟨x, hx⟩ => ⟨X.lieAction Z x, (hf.2 Z x).trans (congrArg _ hx)⟩⟩⟩

private def intertwinerComap {X : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R}
    {f : X.Space →ₗ[ℂ] Y.Space} (hf : X.IsIntertwiner Y f)
    (U : GKStableSubspaces Y.compactAction Y.lieAction) :
    GKStableSubspaces X.compactAction X.lieAction :=
  ⟨U.val.comap f, ⟨fun k x hx => by
      change f (X.compactAction k x) ∈ U.val
      rw [hf.1]
      exact U.prop.1 k _ hx,
    fun Z x hx => by
      change f (X.lieAction Z x) ∈ U.val
      rw [hf.2]
      exact U.prop.2 Z _ hx⟩⟩

/-- With the scalar kernel and Hermitian pairing inputs, an irreducible
module embedded into the opposite induction is a Langlands quotient. -/
def OppositeInductionSubmoduleStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  InductionBasicStatement.{u, v, w} →
  NormalizedInductionSmoothComparisonStatement.{u, v, w} →
  TemperedOppositeIntertwiningStatement.{u, v, w} R →
  TemperedOppositeCoefficientLimitStatement.{u, v, w} R →
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsLanglandsData P σ ν →
    ∀ Y : GKModule.{u, v, max v w} R, Y.IsIrreducible →
      let π := (P.opposite.normalizedInduction σ ν).toFrechet
      let X := GKModule.ofRepresentation π (harishChandraKAction R π) (harishChandraLieAction R π)
        (isHarishChandraModuleOf_harishChandra R π)
      ∀ f : Y.Space →ₗ[ℂ] X.Space, Y.IsIntertwiner X f → Function.Injective f →
        IsLanglandsQuotient P σ ν Y

private theorem quotient_of_common_smallest_submodule
    {X₀ X Y : GKModule.{u, v, w} R} (hY : Y.IsIrreducible)
    {j : X₀.Space →ₗ[ℂ] X.Space} (hj : X₀.IsIntertwiner X j)
    {f : Y.Space →ₗ[ℂ] X.Space} (hf : Y.IsIntertwiner X f) (hInj : Function.Injective f)
    (W : GKStableSubspaces X₀.compactAction X₀.lieAction) (hKer : W.val = LinearMap.ker j)
    (hW : W < ⊤) (hLargest : ∀ U : GKStableSubspaces X₀.compactAction X₀.lieAction, U < ⊤ → U ≤ W)
    (S : GKStableSubspaces X.compactAction X.lieAction) (hS : S ≠ ⊥)
    (hSmallest : ∀ U : GKStableSubspaces X.compactAction X.lieAction, U ≠ ⊥ → S ≤ U) :
    ∃ p : X₀.Space →ₗ[ℂ] Y.Space, X₀.IsIntertwiner Y p ∧ Function.Surjective p := by
  let J := intertwinerRange hj
  let E := intertwinerRange hf
  have hJ : J ≠ ⊥ := by
    intro hBot
    have hRange : LinearMap.range j = ⊥ := congrArg Subtype.val hBot
    have hZero : j = 0 := LinearMap.range_eq_bot.mp hRange
    rw [hZero, LinearMap.ker_zero] at hKer
    exact hW.ne (Subtype.ext hKer)
  have hE : E ≠ ⊥ := by
    intro hBot
    have hRange : LinearMap.range f = ⊥ := congrArg Subtype.val hBot
    have hZero : f = 0 := LinearMap.range_eq_bot.mp hRange
    obtain ⟨y, z, hyz⟩ := hY.1
    exact hyz (hInj (by rw [hZero]; rfl))
  have hSJ : S ≤ J := hSmallest J hJ
  have hSE : S ≤ E := hSmallest E hE
  have hSne : S.val ≠ ⊥ := fun hBot => hS (Subtype.ext hBot)
  obtain ⟨z, hzS, hz⟩ := S.val.ne_bot_iff.mp hSne
  obtain ⟨x₀, hx₀⟩ := LinearMap.mem_range.mp (hSJ hzS)
  obtain ⟨y₀, hy₀⟩ := LinearMap.mem_range.mp (hSE hzS)
  let U := intertwinerComap hj E
  have hx₀U : x₀ ∈ U.val := by
    change j x₀ ∈ E.val
    rw [hx₀]
    exact hSE hzS
  have hU : U = ⊤ := by
    by_contra hProper
    have hx₀W := hLargest U (lt_top_iff_ne_top.mpr hProper) hx₀U
    rw [hKer] at hx₀W
    exact hz (hx₀.symm.trans (LinearMap.mem_ker.mp hx₀W))
  have hJE : J.val ≤ E.val := by
    rintro _ ⟨x, rfl⟩
    change x ∈ U.val
    rw [hU]
    exact Submodule.mem_top
  let U' := intertwinerComap hf J
  have hy₀U' : y₀ ∈ U'.val := by
    change f y₀ ∈ J.val
    rw [hy₀]
    exact hSJ hzS
  have hU' : U'.val = ⊤ := by
    rcases hY.2 U'.val U'.prop.1 U'.prop.2 with he | he
    · rw [he, Submodule.mem_bot] at hy₀U'
      exact (hz (hy₀.symm.trans (by rw [hy₀U', map_zero]))).elim
    · exact he
  have hEJ : E.val ≤ J.val := by
    rintro _ ⟨y, rfl⟩
    change y ∈ U'.val
    rw [hU']
    exact Submodule.mem_top
  let ef := LinearEquiv.ofInjective f hInj
  let p := ef.symm.toLinearMap.comp (j.codRestrict (LinearMap.range f) (fun x =>
    hJE (LinearMap.mem_range_self j x)))
  have hFactor (x : X₀.Space) : f (p x) = j x := by
    exact congrArg Subtype.val (ef.apply_symm_apply ⟨j x, hJE (LinearMap.mem_range_self j x)⟩)
  refine ⟨p, ⟨fun k x => hInj ?_, fun Z x => hInj ?_⟩, fun y => ?_⟩
  · rw [hFactor, hf.1, hFactor, hj.1]
  · rw [hFactor, hf.2, hFactor, hj.2]
  · obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (hEJ (LinearMap.mem_range_self f y))
    exact ⟨x, hInj ((hFactor x).trans hx)⟩

set_option maxHeartbeats 600000 in
theorem oppositeInductionSubmodule : OppositeInductionSubmoduleStatement.{u, v, w} R := by
  intro hBasic hSmooth hIntegral hLimit hR P σ ν hData Y hY π X f hf hInj
  let πH := P.opposite.normalizedInduction σ ν
  let η := P.hermitianDualExponent ν
  let τH := P.opposite.normalizedInduction σ η
  let V := (P.normalizedInduction σ ν).toFrechet
  let hHC := isHarishChandraModuleOf_harishChandra R V
  let X₀ := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V) hHC
  have hUnitary := isUnitary_of_temperedInducing P σ hData.1
  obtain ⟨_, hAdm⟩ := (hBasic 𝔸 G R P.opposite hR).2.2 σ hUnitary hData.1.1
  have hadmπ : IsAdmissibleLC πH.action R.maximalCompact := (hAdm ν).1
  have hadmτ : IsAdmissibleLC τH.action R.maximalCompact := (hAdm η).1
  obtain ⟨e, he⟩ := normalizedInductionHermitianPairing hBasic hSmooth hR
    P.opposite σ ν hUnitary hData.1.1
  obtain ⟨_, _, _, ⟨Wdual, _, hWdual, hLargestDual⟩, _⟩ :=
    langlandsQuotientUniqueFromInputs hBasic hIntegral hLimit hR P.opposite σ η
      (P.isLanglandsData_opposite_hermitianDual hData)
  obtain ⟨S, hS, hSmallest⟩ :=
    hermitianPairingSmallestSubmodule πH τH hadmπ hadmτ e he Wdual hWdual hLargestDual
  obtain ⟨j, hj, _, ⟨W, hKer, hW, hLargest⟩, _⟩ :=
    langlandsQuotientUniqueFromInputs hBasic hIntegral hLimit hR P σ ν hData
  have hj' : X₀.IsIntertwiner X j := hj
  obtain ⟨p, hp, hSurj⟩ :=
    quotient_of_common_smallest_submodule hY hj' hf hInj W hKer hW hLargest S hS hSmallest
  exact ⟨hY, _, _, hHC, p, hp, hSurj⟩

end Langlands.RealReductive
