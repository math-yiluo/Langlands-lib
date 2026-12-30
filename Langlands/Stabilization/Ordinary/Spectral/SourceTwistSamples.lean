import Langlands.Stabilization.Ordinary.Spectral.SourceFreeMultiplier
import Langlands.Stabilization.Ordinary.Spectral.LaurentSamples
import Langlands.Stabilization.Ordinary.Spectral.ProfileSamples

/-! # Local character expansions modulo ambient twists -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2300000

open CategoryTheory MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralTranslation
universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G)
  (outside : Set (Distribution (rationalPoints X.G)))
  {Y : Type} (φ : Y → Distribution (rationalPoints X.G))

/-- Span of the outside distributions and all real exponential twists of
the indicated family. -/
def sourceTwistSpan : Submodule ℂ (Distribution (rationalPoints X.G)) :=
  Submodule.span ℂ (outside ∪ {V | ∃ y l, V = sourceExpTwist C l (φ y)})

theorem sourceExpTwist_zero (U : Distribution (rationalPoints X.G)) : sourceExpTwist C 0 U = U := by
  apply LinearMap.ext
  intro f
  rw [sourceExpTwist, sourceDistributionTwist, LinearMap.dualMap_apply]
  apply congrArg U
  apply Subtype.ext
  funext x
  change (Circle.exp 0 : ℂ) * f x = f x
  simp

theorem sourceTwistSpan_eq (ht : ∀ l y, ∃ y', φ y' = sourceExpTwist C l (φ y)) :
    sourceTwistSpan C outside φ = Submodule.span ℂ (outside ∪ Set.range φ) := by
  unfold sourceTwistSpan
  congr 2
  ext V
  constructor
  · rintro ⟨y, l, rfl⟩
    exact ht l y
  · rintro ⟨y, rfl⟩
    exact ⟨y, 0, (sourceExpTwist_zero C _).symm⟩

variable (a : SourceFreeHeight C)

theorem sourceTwistSpan_restrict {U : Distribution (rationalPoints X.G)}
    (hu : U ∈ sourceTwistSpan C outside φ) :
    (fun f : sourceFreeComponent C hα a outside => fullSourceRow C hα U f.val) ∈
      Submodule.span ℂ (Set.range fun y => fun f : sourceFreeComponent C hα a outside =>
        sourceFreeTransform C hα a outside φ f y) := by
  induction hu using Submodule.span_induction with
  | mem u h =>
    rcases h with h | ⟨y, l, rfl⟩
    · have he : (fun f : sourceFreeComponent C hα a outside => fullSourceRow C hα u f.val) = 0 := by
        funext f
        exact (mem_sourceSpectralTests C).mp f.property.2 _ ⟨u, h, rfl⟩
      rw [he]
      exact Submodule.zero_mem _
    · have he : (fun f : sourceFreeComponent C hα a outside =>
          fullSourceRow C hα (sourceExpTwist C l (φ y)) f.val) =
          (Circle.exp (l a) : ℂ) • (fun f => sourceFreeTransform C hα a outside φ f y) := by
        funext f
        exact fullSourceRow_exp_of_support C hα a _ l _ f.property.1
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => simp only [map_add]; exact Submodule.add_mem _ hu hv
  | smul b u _ hu => simp only [map_smul]; exact Submodule.smul_mem _ b hu

theorem sourceTwistSpan_pointExpansion {U : Distribution (rationalPoints X.G)}
    (hu : U ∈ sourceTwistSpan C outside φ) :
    DiscreteInduction.PointExpansion (sourceFreeTransform C hα a outside φ)
      (fun f => fullSourceRow C hα U f.val) := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (sourceTwistSpan_restrict C hα outside φ a hu)
  refine ⟨c.support, c, fun f => ?_⟩
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using (congrFun hc f).symm

/-- The bound counts ambient twist orbits needed modulo the outside span.
Each selected orbit allows an arbitrary finite linear combination. -/
def SourceTwistExpansion (n : ℕ) (U : Distribution (rationalPoints X.G)) : Prop :=
  ∃ y : Fin n → Y, U ∈ sourceTwistSpan C outside (φ ∘ y)

variable {I : Type} {ψ : (I → ℂˣ) → Distribution (rationalPoints X.G)}
  {n : ℕ} {U : Distribution (rationalPoints X.G)}

theorem SourceTwistExpansion.evaluationSum (h : SourceTwistExpansion C outside ψ n U) :
    Torus.EvaluationSum (sourceFreeTransform C hα a outside ψ) n
      (fun f => fullSourceRow C hα U f.val) := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (sourceTwistSpan_restrict C hα outside (ψ ∘ y) a hy)
  refine ⟨c, y, fun f => ?_⟩
  have he : fullSourceRow C hα U f.val = ∑ k ∈ c.support, c k *
      sourceFreeTransform C hα a outside ψ f (y k) := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, sourceFreeTransform_apply, Function.comp_apply] using
        (congrFun hc f).symm
  refine he.trans (Finset.sum_subset (Finset.subset_univ _) ?_)
  intro k _ hk
  rw [Finsupp.notMem_support_iff.mp hk, zero_mul]

end Langlands.Stabilization.Ordinary.Spectral
