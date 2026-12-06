import Langlands.Analysis.HilbertSchmidtCompactProof
import Langlands.Analysis.TraceClassHilbertSchmidtProof
import Langlands.Representation.Archimedean.CompactLeftFiniteApproximation
import Langlands.Representation.Archimedean.ContinuousCoinducedHilbertTrace
import Langlands.Representation.Unitary.InvariantSubspaceDiscreteDecompositionProof
import Langlands.Representation.Unitary.TestFunctionOperators

/-! # Discrete decomposition of unitary compact-picture realizations -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open ContRepresentation MeasureTheory MeasureTheory.Measure Set
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Analysis.TemperedComponent
open Langlands.CompactRepresentativeWeights
open scoped CompactlySupported InnerProductSpace

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An orthogonal decomposition into closed irreducible invariant subspaces,
with each unitary equivalence class occurring with finite multiplicity. -/
def HasOrthogonalIrreducibleDecomposition (β : G →* (H →L[ℂ] H)) : Prop :=
  ∃ A : Set (Submodule ℂ H),
    (∀ P ∈ A, P ≠ ⊥ ∧ IsClosed (P : Set H) ∧
      (∀ (g : G), ∀ x ∈ P, β g x ∈ P) ∧
      ∀ Q : Submodule ℂ H, Q ≤ P → IsClosed (Q : Set H) →
        (∀ (g : G), ∀ x ∈ Q, β g x ∈ Q) → Q = ⊥ ∨ Q = P) ∧
    A.Pairwise (fun P Q => P ⟂ Q) ∧
    (sSup A).topologicalClosure = ⊤ ∧
    ∀ P ∈ A, ∀ hPi : (∀ (g : G), ∀ x ∈ P, β g x ∈ P),
      {Q : Submodule ℂ H | Q ∈ A ∧ ∃ U : P ≃ₗᵢ[ℂ] Q,
        ∀ (g : G) (x : P), (U ⟨β g x, hPi g x x.2⟩ : H) = β g (U x)}.Finite

omit [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
private theorem isTestFunction_compactlySupported (f : G →C_c ℂ) : IsTestFunction f := by
  obtain ⟨M, hM⟩ := f.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    f.continuous.continuousOn
  refine ⟨f.continuous.measurable, ⟨max M 0, fun g => ?_⟩, f.hasCompactSupport⟩
  by_cases hg : g ∈ tsupport f
  · exact (hM g hg).trans (le_max_left _ _)
  · simpa only [image_eq_zero_of_notMem_tsupport hg, norm_zero] using le_max_right M 0

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {P K : Subgroup G} [CompactSpace K] {d : ℕ}
  {π : ContRepresentation ℂ P V} {σ : ContRepresentation ℂ (P ⊓ K : Subgroup G) V}
  (hσ : ∀ p : (P ⊓ K : Subgroup G), σ p = π (Subgroup.inclusion inf_le_left p))
  (hPK : Function.Surjective fun a : P × K => (a.1 : G) * (a.2 : G))
  (logP : P →ₜ* Multiplicative (Fin d → ℝ))
  (hlog : ∀ p : (P ⊓ K : Subgroup G), logP (Subgroup.inclusion inf_le_left p) = 1)
  (hP : IsClosed (P : Set G)) (hπ : Continuous fun x : P × V => π x.1 x.2)
  (μ : Measure G) [μ.IsHaarMeasure]
  (z : Fin d → ℂ) (β : G →* (H →L[ℂ] H)) (hβ : IsContinuousRepresentation β)
  (J : σ.coindV (subgroupInclusionHom inf_le_right) →L[ℂ] H)
  (hinj : Function.Injective J) (hdense : DenseRange J)

variable (hact : ∀ g w, J (coinducedExponentialTwistCompact hσ hPK logP hlog hP
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)) hπ z g w) = β g (J w))
  (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (hd : Dense (finiteWeights (K := K) : Set C(K, ℂ)))

include hact hinj hdense ν hd in
/-- In a dense isometric Hilbert realization of a compact picture, every
compactly supported continuous test integrates to a compact operator when
finite translation weights are uniformly dense on the compact subgroup. -/
theorem isCompactOperator_coinducedExponentialTwist_testOp
    (hnorm : ∀ g x, ‖β g x‖ = ‖x‖) (f : G →C_c ℂ) :
    IsCompactOperator (testOp μ β hβ f (isTestFunction_compactlySupported f)) := by
  let S := {T : H →L[ℂ] H | IsCompactOperator T}
  have hclosed : IsClosed S := isClosed_setOfPred_isCompactOperator
  change testOp μ β hβ f (isTestFunction_compactlySupported f) ∈ S
  apply hclosed.closure_eq.subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨f', hdim, hnear⟩ := exists_compactLeftFinite_integralNear ν μ hd f hε
  let : FiniteDimensional ℂ (compactLeftTranslateSpan K f'.toContinuousMap) := hdim
  let B : H →L[ℂ] H := testOp μ β hβ f' (isTestFunction_compactlySupported f')
  refine ⟨B, ?_, ?_⟩
  · have hBformula (x : H) : B x = ∫ g, f'.toContinuousMap g • β g x ∂μ := rfl
    have hB := isTraceClass_and_operatorTrace_eq_coinducedExponentialTwistTrace
      (K := K) (P := P) (V := V) (H := H) (σ := σ) (π := π)
      hσ hPK logP hlog hP hπ μ f'.toContinuousMap f'.hasCompactSupport
      z β J hinj hdense (fun g w => hact g w) B hBformula
    exact hilbertSchmidtCompact H H B (isHilbertSchmidt_of_isTraceClass B hB.1)
  · rw [dist_comm, dist_eq_norm]
    exact (norm_testOp_sub_le β hβ hnorm f' f (isTestFunction_compactlySupported f')
      (isTestFunction_compactlySupported f)).trans_lt hnear

include hβ μ hact hinj hdense ν hd in
/-- A unitary Hilbert realization of the compact picture with dense
finite-translation weights decomposes discretely with finite multiplicities. -/
theorem coinducedExponentialTwist_discreteDecomposition
    (hunit : ∀ g x y, ⟪β g x, β g y⟫_ℂ = ⟪x, y⟫_ℂ) :
    HasOrthogonalIrreducibleDecomposition β := by
  let hnorm (g : G) := (LinearMap.norm_map_iff_inner_map_map (β g)).2 (hunit g)
  have hcont := continuous_orbit hβ
  have hmeas (x : H) : AEStronglyMeasurable (fun g => β g x) μ :=
    (hcont x).stronglyMeasurable.aestronglyMeasurable
  have hcompact (f : G →C_c ℂ) (hf : Integrable f μ) :
      IsCompactOperator ((integratedIsometricAction μ β hnorm hmeas f hf).comp
        (⊤ : Submodule ℂ H).subtypeL) := by
    have heq : integratedIsometricAction μ β hnorm hmeas f hf =
        testOp μ β hβ f (isTestFunction_compactlySupported f) :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [heq]
    exact (isCompactOperator_coinducedExponentialTwist_testOp hσ hPK logP hlog hP hπ
      μ z β hβ J hinj hdense hact ν hd hnorm f).comp_clm _
  obtain ⟨S, hS, horth, hspan, hmult⟩ :=
    invariantSubspaceDiscreteDecomposition μ β hunit hcont (⊤ : Submodule ℂ H)
      isClosed_univ (fun _ _ _ => Submodule.mem_top) hcompact
  exact ⟨S, fun P hP' => (hS P hP').2, horth, hspan, hmult⟩

end Langlands.Archimedean
