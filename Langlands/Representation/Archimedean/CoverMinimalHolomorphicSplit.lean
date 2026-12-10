import Langlands.Representation.Archimedean.CoverMinimalCompactSections
import Langlands.Representation.Archimedean.CoverOppositeMassHolomorphy
import Langlands.Representation.Archimedean.CoverSplitApproximateIdentityHolomorphy
import Langlands.Representation.Archimedean.CoverSplitSmoothApproximateIdentity

/-! # Holomorphic split approximate identities on a compact parameter neighborhood -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Set MeasureTheory MeasureTheory.Measure

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (σ : P.coverM p →* (V →L[ℂ] V))
  [LocallyCompactSpace (P.coverContractingParabolic p)]
  [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (P.CoverCompactQuotient p)] [MeasurableSpace P.oppositePair.nilradicalLieSpace]
  [CompactSpace (R.coverMaximalCompact p)] (κ : Measure (R.coverMaximalCompact p))
  [IsHaarMeasure κ] [Measure.IsMulRightInvariant κ]
  {d : ℕ} (b : Module.Basis (Fin d) ℝ R.realKAlgebra)

local notation "K" => R.coverMaximalCompact p
local notation "mass" => P.coverOppositePowerMass p hp hP κ
local notation "scalar" => P.coverOppositeKernelScalar p hp hP κ
local notation "normalize" => P.coverSplitAverageNormalization p hp hP κ
local notation "q" => P.compactSmoothLeftSeminorm p σ hp b
local notation "split" => P.coverSplitSmoothApproximateIdentity p hp hP κ

/-- Localized sections and split operators with uniform bounds on a compact
parameter neighborhood and holomorphic normalization on its interior. -/
structure CoverMinimalHolomorphicSplitData (Q : Set P.ComplexDual) where
  neighborhood : Set P.ComplexDual
  isCompact_neighborhood : IsCompact neighborhood
  subset_interior : Q ⊆ interior neighborhood
  seed : C(K, V)
  generator : C(K, V)
  generator_finiteOrbit : FiniteDimensional ℂ
    (Submodule.span ℂ (Set.range fun g : K => fun k => generator (g⁻¹ * k)))
  inducedGenerator : ∀ ν : P.ComplexDual, P.inducedSmooth p σ ν
  restrict_inducedGenerator : ∀ ν (k : K), (inducedGenerator ν).val (k : E) = generator k
  power : ℕ
  mass_pos : 0 < mass power
  scalarLowerBound : ℝ
  scalarLowerBound_pos : 0 < scalarLowerBound
  scalar_bound : ∀ ν ∈ neighborhood, scalarLowerBound ≤ ‖scalar ν seed power‖
  normalization_holomorphic : ∀ s : ℝ,
    DifferentiableOn ℂ (fun ν : P.ComplexDual => normalize ν seed power s) (interior neighborhood)
  operatorBound : ℝ
  operatorBound_nonneg : 0 ≤ operatorBound
  errorBound : ℝ
  errorBound_nonneg : 0 ≤ errorBound
  decay : ℝ
  decay_pos : 0 < decay
  smooth_bounds : ∀ ν ∈ neighborhood, ∀ s ≥ (0 : ℝ), ∀ m u,
    q m (split (inducedGenerator ν) seed power s u) ≤ operatorBound * q m u ∧
    q m (split (inducedGenerator ν) seed power s u - u) ≤
      errorBound * Real.exp (-s * decay) * q (m + 1) u

set_option maxHeartbeats 600000 in
/-- The split identities depend holomorphically on the parameter in operator norm. -/
theorem CoverMinimalHolomorphicSplitData.differentiableOn_split [Measure.IsInvInvariant κ]
    {Q : Set P.ComplexDual} (D : P.CoverMinimalHolomorphicSplitData p hp hP σ κ b Q) (s : ℝ) :
    DifferentiableOn ℂ
      (fun ν : P.ComplexDual =>
        P.coverSplitApproximateIdentity p hp hP κ (D.inducedGenerator ν) D.seed D.power s)
      (interior D.neighborhood) :=
  P.differentiableOn_coverSplitApproximateIdentity p hp hP κ D.inducedGenerator D.generator
    D.restrict_inducedGenerator D.seed D.power s (D.normalization_holomorphic s)

variable [BorelSpace (P.CoverCompactQuotient p)] [BorelSpace P.oppositePair.nilradicalLieSpace]
  [MeasurableSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [BorelSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  (η : Measure ((P.coverM p).comap (R.coverMaximalCompact p).subtype))
  [IsProbabilityMeasure η] [Measure.IsMulLeftInvariant η] [Measure.IsMulRightInvariant η]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
include η in
/-- Choose the localization and normalization together so that the mass is
holomorphic and the smooth approximation estimates hold for the same power. -/
theorem nonempty_coverMinimalHolomorphicSplitData
    (hσc : IsContinuousRepresentation σ) (hσ : ∀ (m : P.coverM p) v, ‖σ m v‖ = ‖v‖)
    (hirr : IsTopologicallyIrreducible σ) (hr : P.IsAmbientRegular)
    {Q : Set P.ComplexDual} (hQ : IsCompact Q) :
    Nonempty (P.CoverMinimalHolomorphicSplitData p hp hP σ κ b Q) := by
  let : Nontrivial V := hirr.1
  let : FiniteDimensional ℂ V := finiteDimensional_inducingSpace_of_minimal p P σ hp hP hσc hσ hirr
  let : FiniteDimensional ℂ P.ComplexDual := (ComplexDual.coordinates P).symm.finiteDimensional
  obtain ⟨Q', hQ', hsub⟩ := exists_compact_superset hQ
  obtain ⟨f, hf, hf₁, hfCov, hfOrbit⟩ :=
    exists_continuousCoverCompactSection_of_minimal p P σ hp hP hσc
  let seed : C(K, V) := ⟨f, hf⟩
  obtain ⟨n₀, hmass⟩ := P.exists_differentiableOn_coverOppositeVectorMass p hp hP κ (V := V) hQ'
  obtain ⟨J, N, hN, _, hpos, B, hB, C, hC, δ, hδ, β, hβ, hb⟩ :=
    P.exists_coverSplitSmoothApproximateIdentity_bounds_with_lower_bound
      p hp hP κ η hσc hσ hirr b hr hQ' seed hf₁ n₀
  let v := coverLocalizedCompactSection p P hp seed (J + N)
  have hv := finiteDimensional_leftTranslate_coverLocalizedCompactSection p P hp seed hfOrbit (J + N)
  let F (ν : P.ComplexDual) := extendCoverCompactSection_of_minimal p P σ hp hP ν v hv
    (coverLocalizedCompactSection_covariance_of_minimal p P hp hP σ seed hfCov (J + N))
  have hF (ν : P.ComplexDual) (k : K) : (F ν).val (k : E) = v k :=
    congrFun (inducedCompactRestriction_extendCoverCompactSection_of_minimal p P σ hp hP ν v hv
      (coverLocalizedCompactSection_covariance_of_minimal p P hp hP σ seed hfCov (J + N))) k
  let w := coverLocalizedCompactSection p P hp seed J
  have hScalar (ν : P.ComplexDual) (hν : ν ∈ Q') : β ≤ ‖scalar ν w N‖ := (hb ν hν).1
  refine ⟨⟨Q', hQ', hsub, w, v, hv, F, hF, N, hpos, β, hβ, hScalar, ?_, B, hB, C, hC,
    δ, hδ, fun ν hν s hs m u => (hb ν hν).2 s hs (F ν) (hF ν) m u⟩⟩
  intro s
  apply P.differentiableOn_coverSplitAverageNormalization p hp hP κ w N s (hmass N hN w)
  intro ν hν hzero
  exact (not_le_of_gt hβ) (by simpa [hzero] using hScalar ν (interior_subset hν))

end Langlands.RealReductive.ParabolicPair
