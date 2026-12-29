import Langlands.Stabilization.Ordinary.Spectral.SourceHeightCut
import Langlands.Stabilization.TwistedElliptic.SpecialSeparation

/-! # Unitary twists and the height decomposition on source tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

open CategoryTheory Langlands.GroupScheme Langlands.Endoscopy.GeometricTransfer
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G) (d : SourceHeightQuotient C → ℂ)

private def scaledTest (f : C.compactTests) : C.compactTests :=
  ∑ q ∈ (finite_sourceHeightClasses C f).toFinset, d q • sourceHeightCut C hα q f

private theorem scaledTest_apply (f : C.compactTests) (x : rationalPoints X.G) :
    (scaledTest C hα d f).val.val x = d (sourceHeightClass C x) * f.val.val x := by
  let ev : C.compactTests →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp ((twistedHeight X.α).ac.subtype.comp C.compactTests.subtype)
  change ev (scaledTest C hα d f) = _
  rw [scaledTest, map_sum, Finset.sum_eq_single (sourceHeightClass C x)]
  · change d _ * (sourceHeightCut C hα _ f).val.val x = _
    rw [sourceHeightCut_apply, ite_eq_left rfl]
  · intro q _ hq
    change d q * (sourceHeightCut C hα q f).val.val x = 0
    rw [sourceHeightCut_support C hα q f (Ne.symm hq), mul_zero]
  · intro hn
    have hx : f.val.val x = 0 := by
      by_contra he
      exact hn ((finite_sourceHeightClasses C f).mem_toFinset.mpr ⟨x, he, rfl⟩)
    change d _ * (sourceHeightCut C hα _ f).val.val x = 0
    rw [sourceHeightCut_apply, ite_eq_left rfl, hx, mul_zero]

/-- Multiply a compact modulo centre test by a scalar function of the height class. -/
def sourceHeightScale : Module.End ℂ C.compactTests where
  toFun := scaledTest C hα d
  map_add' f g := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    change (scaledTest C hα d (f + g)).val.val x =
      (scaledTest C hα d f).val.val x + (scaledTest C hα d g).val.val x
    rw [scaledTest_apply, scaledTest_apply, scaledTest_apply, ← mul_add]
    rfl
  map_smul' a f := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    change (scaledTest C hα d (a • f)).val.val x = a * (scaledTest C hα d f).val.val x
    rw [scaledTest_apply, scaledTest_apply, mul_left_comm]
    rfl

theorem sourceHeightScale_apply (f : C.compactTests) (x : rationalPoints X.G) :
    (sourceHeightScale C hα d f).val.val x = d (sourceHeightClass C x) * f.val.val x :=
  scaledTest_apply C hα d f x

theorem sourceClassSlice_scale (q : SourceHeightQuotient C) (f : C.compactTests) :
    sourceClassSlice C hα q (sourceHeightScale C hα d f) =
      d q • sourceClassSlice C hα q f := by
  apply Subtype.ext
  funext x
  change sourceClassSlice C hα q (sourceHeightScale C hα d f) x = d q * sourceClassSlice C hα q f x
  rw [sourceClassSlice_apply, sourceHeightScale_apply, sourceClassSlice_apply, mul_left_comm]
  by_cases hx : (ordinaryChart X.D.reductive).height x = q.out
  · have he : sourceHeightClass C x = q := by
      unfold sourceHeightClass
      rw [hx]
      exact Quotient.out_eq q
    rw [he]
  · simp [point, hx]

theorem unitary_separates_height {Q : Type*} [AddCommGroup Q] {q r : Q} (hne : q ≠ r) :
    ∃ χ : Multiplicative Q →* Circle,
      (χ (Multiplicative.ofAdd q) : ℂ) ≠ (χ (Multiplicative.ofAdd r) : ℂ) := by
  have h : Multiplicative.ofAdd q / Multiplicative.ofAdd r ≠ 1 :=
    div_ne_one.mpr (Multiplicative.ofAdd.injective.ne hne)
  obtain ⟨χ, hχ⟩ := TwistedElliptic.exists_hom_circle_ne_one h
  rw [map_div] at hχ
  exact ⟨χ, fun he => hχ (div_eq_one.mpr (Subtype.ext he))⟩

/-- Stability of the span of the off-component rows under all unitary height twists. -/
def SourceTwistStable (outside : Set (C.compactTests →ₗ[ℂ] ℂ)) : Prop :=
  ∀ (χ : Multiplicative (SourceHeightQuotient C) →* Circle), ∀ U ∈ outside,
    U.comp (sourceHeightScale C hα (fun q => χ (Multiplicative.ofAdd q))) ∈
      Submodule.span ℂ outside

theorem sourceSpectralTests_separates {outside : Set (C.compactTests →ₗ[ℂ] ℂ)}
    (ho : SourceTwistStable C hα outside) :
    SeparatesSourceHeights C (sourceSpectralTests C outside) := by
  intro q r hne
  obtain ⟨χ, hχ⟩ := unitary_separates_height hne
  let a : SourceHeightQuotient C → ℂ := fun i => χ (Multiplicative.ofAdd i)
  refine ⟨a, hχ, fun f hf => ⟨sourceHeightScale C hα a f, ?_, sourceHeightScale_apply C hα a f⟩⟩
  rw [mem_sourceSpectralTests] at hf ⊢
  intro U hu
  have hs : Submodule.span ℂ outside ≤ LinearMap.ker (LinearMap.applyₗ f) :=
    Submodule.span_le.mpr fun u h => hf u h
  exact hs (ho χ U hu)

theorem sourceSpectralTests_eq_iSup_of_twist {outside : Set (C.compactTests →ₗ[ℂ] ℂ)}
    (ho : SourceTwistStable C hα outside) :
    sourceSpectralTests C outside = ⨆ q, sourceTraceComponent C q outside :=
  sourceSpectralTests_eq_iSup C hα outside (sourceSpectralTests_separates C hα ho)

end Langlands.Stabilization.Ordinary.Spectral
