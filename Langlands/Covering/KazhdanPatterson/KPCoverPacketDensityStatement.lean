import Langlands.Covering.KazhdanPatterson.KPTraceCentralLabels
import Langlands.Covering.KazhdanPatterson.KPDiscreteLabelSpace
import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverStatement
import Langlands.Representation.Archimedean.HarishChandraCharacterEigendistribution

/-! # Archimedean densities for the selected summands of a covering trace -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Archimedean
open Langlands.Geometry.Manifold Langlands.TraceFormula KPTraceCoverData
open scoped Manifold ContDiff _root_.InnerProductSpace
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open Langlands.Analysis.OperatorIdeals
open scoped Classical

/-- On suitable central fibres, any testwise summable selection of the
weighted irreducible traces of a labelled operator has a density in every
archimedean Lie group atlas. -/
def KPCoverPacketDensityStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
    (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    (∀ X ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    B.Pairwise (fun X Y => X ⟂ Y) →
  ∃ d, C.TraceCentralLabels ν hν B d ∧
    ∀ a : ℝ, ∀ B₀ ⊆ B,
    let H := kpLabelSpace hν C.ε.val B₀ d a
    let π := (kpLabelAction hν C.ε.val B₀ d a).comp Γ.subtype
    ∀ (hc : IsContinuousRepresentation π) (S T : H →L[ℂ] H)
      (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [T2Space Γ] [SecondCountableTopology Γ] [ChartedSpace E Γ] [LieGroup 𝓘(ℝ, E) ∞ Γ]
      [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure],
    let Test := ManifoldTestFunction 𝓘(ℝ, E) Γ
    let Z := fun b : Test => kpLabelExtension hν C.ε.val B₀ d a
      (S ∘L (integratedManifoldTestAction 𝓘(ℝ, E) π hc μ b ∘L T))
    ∀ (ι : Type) (i : ι → Submodule ℂ (Lp ℂ 2 ν)) (α : ι → ℂ) (P : ι → Test →ₗ[ℂ] ℂ),
      (∀ k, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
        (τ : Γ →* (V →L[ℂ] V)) (ht : IsContinuousRepresentation τ),
        (∀ g x y, ⟪τ g x, τ g y⟫_ℂ = ⟪x,y⟫_ℂ) ∧ IsTopologicallyIrreducible τ ∧
        ∀ b : Test, let L := integratedManifoldTestAction 𝓘(ℝ, E) τ ht μ b
                    IsTraceClass L ∧ P k b = operatorTrace L) →
    let u := fun (b : Test) k => if d (i k) = a then α k * P k b else 0
    (∀ b, IsTraceClass (Z b) ∧ (∀ k, kpDiscreteTraceWeight B (Z b) (i k) = u b k) ∧ Summable (u b)) →
    ∃ Θ : Γ → ℂ, LocallyIntegrable Θ μ ∧
      ∀ b : Test, HasSum (u b) (∫ x, b.val x * Θ x ∂μ)

end Langlands.KazhdanPatterson
