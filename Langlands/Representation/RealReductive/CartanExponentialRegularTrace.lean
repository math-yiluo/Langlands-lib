import Langlands.Representation.RealReductive.CartanExponentialParametrization
import Langlands.Representation.Archimedean.HarishChandraRegularGermEquations

/-! # Local Weyl bounds for smooth representatives of invariant eigendistributions -/

set_option autoImplicit false
noncomputable section

open Filter Langlands.Analysis Langlands.Geometry.Manifold MeasureTheory Module
open Langlands.Algebra.HarishChandra
open Langlands.Algebra LieAlgebra LieModule
open scoped ContDiff Manifold Topology

namespace Langlands.Archimedean

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]

local notation "I" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra I G
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G))
local notation "Test" => ManifoldTestFunction I G
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

open private Langlands.Archimedean.eqOn_of_supportedTest_integrals_eq from
  Langlands.Representation.Archimedean.HarishChandraRegularTraceRestriction

/-- The central equations hold for any smooth representative on the regular locus. -/
theorem IsSmoothHaarRepresentativeOn.exists_regularEigenfunctionGerms
    (μ : Measure G) [μ.IsHaarMeasure] {D : Test →ₗ[ℂ] ℂ}
    (hclass : IsHarishChandraClass (G := G) I)
    (hD : IsHarishChandraInvariantEigendistribution I D) {Θ : G → ℂ}
    (hΘ : IsSmoothHaarRepresentativeOn I μ D Reg Θ) :
    ∃ ξ : Z → ℂ, HasRegularEigenfunctionGerms Θ ξ := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hright : μ.IsMulRightInvariant := by
    refine ⟨fun g => ?_⟩
    have he := map_conjugation_eq_of_harishChandraClass I hclass μ g⁻¹
    simp only [inv_inv] at he
    rw [show (fun x : G => g⁻¹ * x * g) = (fun x => x * g) ∘ (fun x => g⁻¹ * x) from rfl,
      ← Measure.map_map (measurable_mul_const g) (measurable_const_mul g⁻¹),
      map_mul_left_eq_self] at he
    exact he
  choose ξ hcentral using fun z : Z => hD.2 z.val
    (fun a => (Subalgebra.mem_center_iff.mp z.property a).symm)
  obtain ⟨θ, hθ, hgerm⟩ := hD.1.exists_regularEigenfunctionGerms μ hclass hright
    (ξ := ξ) hcentral
  have hopen : IsOpen Reg := isOpen_setOf_isHarishChandraRegular I
  have heq : Set.EqOn θ Θ Reg := by
    refine Langlands.Archimedean.eqOn_of_supportedTest_integrals_eq I μ hopen hθ.1.continuousOn hΘ.1.continuousOn ?_
    intro f hf
    obtain ⟨hi, h₁⟩ := hθ.2.2 f hf
    obtain ⟨hj, h₂⟩ := hΘ.2.2 f hf
    exact ⟨hi, hj, h₁.symm.trans h₂⟩
  refine ⟨ξ, fun g hg => ?_⟩
  obtain ⟨f, hf, hrest⟩ := hgerm g hg
  exact ⟨f, hf.trans (heq.eventuallyEq_of_mem (hopen.mem_nhds hg)), hrest⟩

/-- Boundedness at the origin on each translated full rank toral exponential slice.
The base point may be singular, and the bound may depend on the slice. -/
def HasLocalCartanExponentialBound (Θ : G → ℂ) : Prop :=
  ∀ (C : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (b : G),
    C ≤ realAdjointFixedSubalgebra 𝓘(ℝ, E) b → IsToralLieSubalgebra C →
    finrank ℝ C = LieAlgebra.rank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in 𝓝 (0 : (C.toSubmodule : Submodule ℝ E)),
      IsHarishChandraRegular 𝓘(ℝ, E) (b * cartanExponentialParam C x) →
      Real.sqrt |(shiftedAdjointCharpoly 𝓘(ℝ, E) (b * cartanExponentialParam C x)).coeff
        (adjointGeneralizedFixedDimension 𝓘(ℝ, E) (b * cartanExponentialParam C x))| *
          ‖Θ (b * cartanExponentialParam C x)‖ ≤ M

/-- Smooth regular representatives of invariant eigendistributions satisfy the local bound. -/
theorem IsSmoothHaarRepresentativeOn.hasLocalCartanExponentialBound
    (μ : Measure G) [μ.IsHaarMeasure] {D : Test →ₗ[ℂ] ℂ}
    (hclass : IsHarishChandraClass (G := G) I)
    (hD : IsHarishChandraInvariantEigendistribution I D) {Θ : G → ℂ}
    (hΘ : IsSmoothHaarRepresentativeOn I μ D Reg Θ) : HasLocalCartanExponentialBound (E := E) Θ := by
  obtain ⟨ξ, hgerm⟩ := hΘ.exists_regularEigenfunctionGerms μ hclass hD
  intro C b hb hC hd
  exact exists_bound_cartanExponentialParam C μ hclass b hb hC hd hgerm

end Langlands.Archimedean
