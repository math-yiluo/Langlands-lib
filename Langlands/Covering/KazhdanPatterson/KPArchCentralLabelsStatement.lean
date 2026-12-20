import Langlands.Covering.KazhdanPatterson.KPTraceCentralLabels
import Langlands.Covering.KazhdanPatterson.KPDiscreteLabelSpace
import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverStatement
import Langlands.Representation.Archimedean.HarishChandraCharacterEigendistribution

/-! # Joint central labels on the discrete spectrum of the rank-two cover -/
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

/-- One real labelling gives both the weak adelic eigenvalues and a common
infinitesimal character on the closed genuine part of each fibre, even after
retaining only a subfamily of the given decomposition. -/
def KPArchCentralLabelsStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [T2Space Γ] [SecondCountableTopology Γ] [ChartedSpace E Γ] [LieGroup 𝓘(ℝ, E) ∞ Γ],
    IsHarishChandraClass (G := Γ) 𝓘(ℝ, E) →
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) Γ := LieGroup.of_le (n := ∞) (by simp)
  let U := UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra 𝓘(ℝ, E) Γ)
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
    (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    (∀ X ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    B.Pairwise (fun X Y => X ⟂ Y) →
  ∃ d, C.TraceCentralLabels ν hν B d ∧
    ∀ z : U, (∀ u, Commute z u) → ∃ c : ℝ → ℂ,
    ∀ a : ℝ, ∀ B₀ ⊆ B,
    let π := (kpLabelAction hν C.ε.val B₀ d a).comp Γ.subtype
    ∀ (hc : IsContinuousRepresentation π) [MeasurableSpace Γ] [BorelSpace Γ]
      (μ : Measure Γ) [μ.IsHaarMeasure],
    let L := integratedManifoldTestAction 𝓘(ℝ, E) π hc μ
    ∀ f, L (leftRegularTestEnvelopingAction 𝓘(ℝ, E) z f) = c a • L f

end Langlands.KazhdanPatterson
