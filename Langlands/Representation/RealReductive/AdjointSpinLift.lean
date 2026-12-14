import Langlands.LinearAlgebra.CliffordSpinLift
import Langlands.Representation.RealReductive.AdjointSpinRhoProof
import Langlands.Representation.RealReductive.IdentityComponentDerivedCenter

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.QuadraticForm
open private polar_trace_nondegenerate from Langlands.Representation.RealReductive.AdjointSpinRhoProof

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

/-- Every adjoint action from the identity component lifts to a normalized even
Clifford unit for the trace form. -/
theorem adjoint_mem_spin_range (g : G) (hg : g ∈ Subgroup.connectedComponentOfOne G) :
    R.adjoint g ∈ (CliffordSpinLift.vectorAction R.lieAlgebraTraceForm.toQuadraticMap).range := by
  let Q := R.lieAlgebraTraceForm.toQuadraticMap
  let S := (CliffordSpinLift.vectorAction Q).range.comap R.adjoint
  suffices Subgroup.closure (Set.range R.exp) ≤ S from
    this (R.connectedComponentOfOne_le_closure_range_exp hg)
  rw [Subgroup.closure_le]
  rintro _ ⟨X, rfl⟩
  let Y := (2⁻¹ : ℝ) • X
  have hY : Y + Y = X := by
    unfold Y
    rw [← add_smul, show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, one_smul]
  let E : Q.IsometryEquiv Q := ⟨R.adjoint (R.exp Y),
    fun v => R.lieAlgebraTraceForm_adjoint (R.exp Y) v v⟩
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨l, hl⟩ := exists_reflectionWord Q (polar_trace_nondegenerate R) E
  have he : Even (l ++ l).length := ⟨l.length, List.length_append⟩
  have hv : reflectionWordValue Q (l ++ l) = reflectionWordValue Q l ^ 2 := by
    rw [reflectionWordValue, List.map_append, List.prod_append, sq]
    rfl
  obtain ⟨s, hs⟩ := (exists_cliffordSpinLift_iff Q (polar_trace_nondegenerate R)
    (l ++ l) he).mpr ⟨_, hv⟩
  refine ⟨s, ?_⟩
  rw [hs, reflectionWord_append, hl, ← hY, R.exp_add_of_commute (Commute.refl _), map_mul]
  rfl

end Langlands.RealReductive.RealReductiveGroup
