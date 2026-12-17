import Langlands.Covering.KazhdanPatterson.KPDiscreteLabelSpace
import Langlands.Covering.KazhdanPatterson.KPFiniteLevelKernel
import Langlands.Covering.KazhdanPatterson.KPGenuineArchKernel
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors

/-! # Restricted covering operators with a label projection -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global Langlands.Analysis Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis
open NormalizedTwoCocycle.Extension (inl)
open scoped Manifold ContDiff Classical

attribute [local instance] trivialCoefficientAction

/-- The coefficient group lies over the identity at all finite places. -/
def kpPureArchimedeanInl {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {A : Type} [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) : A →* kpPureArchimedeanSubgroup D :=
  (inl D.cocycle).codRestrict _ fun a => by
    change AdelicGL.finite K r (kpNumberFieldAdelicProjection D (inl D.cocycle a)) = 1
    rw [kpNumberFieldAdelicProjection_inl, map_one]

/-- One anti-genuine infinite test converts each labelled square, extended by
zero, into a product of full-space actions with a right label projection. -/
def KPLabelRestrictedActionStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) [NeZero n] (c : ℤ)
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ (r+1) c),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  let Γ := kpPureArchimedeanSubgroup C.datum
  let i := kpPureArchimedeanInl C.datum
  letI : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E Γ] [LieGroup 𝓘(ℝ, E) ∞ Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    (m : Measure Γ) [m.IsHaarMeasure] (s : ManifoldTestFunction 𝓘(ℝ, E) Γ),
    ∃ b : ManifoldTestFunction 𝓘(ℝ, E) Γ,
    (∀ x, b.val x = (Fintype.card (rootsOfUnity n K) : ℂ)⁻¹ * ∑ a, (C.ε.val a : ℂ) *
      ∫ y, star (s.val y) * s.val (y * (i a * x)) ∂m) ∧
    (∀ a x, b.val (i a * x) = (C.ε.val a : ℂ)⁻¹ * b.val x) ∧
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ),
    let M := kpLabelSpace hν C.ε.val B d t
    let R := kpLabelAction hν C.ε.val B d t
    let σ := R.comp Γ.subtype
    ∀ (hσ : IsContinuousRepresentation σ)
      {G : Type} [Group G] (j : G →* C.datum.cocycle.Extension) (U : Subgroup G)
      {S : Type} {D : S → Type} [∀ v, Group (D v)] (ι : ∀ v, D v →* G)
      [∀ v, TopologicalSpace (D v)] [∀ v, SecondCountableTopology (D v)]
      [∀ v, MeasurableSpace (D v)] [∀ v, BorelSpace (D v)]
      (μ : ∀ v, Measure (D v)) [∀ v, (μ v).IsHaarMeasure],
    let π := R.comp j
    let ρ := (kpL2BoundedAction hν).comp j
    ∀ (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ v x, Continuous fun a => π (ι v a) x)
      (hρ : ∀ v x, Continuous fun a => ρ (ι v a) x)
      (f : ∀ v, SchwartzBruhat (D v)) (l : List S),
    let L := integratedManifoldTestAction 𝓘(ℝ, E) σ hσ m s
    let T := kpFiniteTests π ι μ hn hc f l ∘L
      ((L.adjoint ∘L L) ∘L (fixedSpace π U).starProjection)
    let A := C.genuineArchKernel hν m b.val
      (b.contMDiff.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
    let F := kpFiniteTests ρ ι μ (fun g x => (kpL2RightTranslate ν hν (j g)).norm_map x) hρ f l
    kpLabelExtension hν C.ε.val B d t T =
      (F ∘L (A ∘L (fixedSpace ρ U).starProjection)) ∘L M.starProjection

end Langlands.KazhdanPatterson
