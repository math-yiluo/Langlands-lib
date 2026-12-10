import Langlands.Representation.RealReductive.RegularCharacter
import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Langlands.Analysis.OperatorTraceProof
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # The regular character of a finite orthogonal sum -/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean

namespace Langlands.RealReductive

section Trace

variable {G E ι : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Fintype ι]
  (π : G →* (E →L[ℂ] E)) (V : ι → Submodule ℂ E) [∀ i, CompleteSpace (V i)]
  (hV : ∀ i g (x : V i), π g x ∈ V i)

private theorem traceClass_sum_trace {J : Type*} (s : Finset J) (A : J → E →L[ℂ] E)
    (hA : ∀ i, IsTraceClass (A i)) :
    IsTraceClass (∑ i ∈ s, A i) ∧ operatorTrace (∑ i ∈ s, A i) = ∑ i ∈ s, operatorTrace (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, isTraceClass_zero, operatorTrace_zero, and_self]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨isTraceClass_add _ _ (hA i) ih.1, by rw [operatorTrace_add _ _ (hA i) ih.1, ih.2]⟩

/-- In a finite orthogonal sum of invariant subspaces, integrated traces add. -/
theorem hasTraceOn_sum_of_orthogonalFamily
    (hOrthogonal : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ))
    (hSpan : (⨆ i, V i) = ⊤)
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    (f : G → ℂ) (c : ι → ℂ)
    (hTrace : ∀ i, HasTraceOn (invariantSubmoduleRepresentation π (V i) (hV i)) H μ f (c i)) :
    HasTraceOn π H μ f (∑ i, c i) := by
  choose T hTclass hTtrace hTintegral using hTrace
  let A (i : ι) : E →L[ℂ] E := ((V i).subtypeL.comp (T i)).comp (V i).orthogonalProjectionOnto
  have hA (i : ι) : IsTraceClass (A i) ∧ operatorTrace (A i) = c i := by
    obtain ⟨hi, _, hEq⟩ := operatorTraceCyclicity (V i) E (T i)
      (V i).subtypeL (V i).orthogonalProjectionOnto (hTclass i)
    have hId : (V i).orthogonalProjectionOnto.comp (V i).subtypeL =
        ContinuousLinearMap.id ℂ (V i) :=
      ContinuousLinearMap.ext (V i).orthogonalProjectionOnto_mem_subspace_eq_self
    rw [hId, ContinuousLinearMap.comp_id] at hEq
    exact ⟨hi, hEq.trans (hTtrace i)⟩
  obtain ⟨hClass, hSum⟩ := traceClass_sum_trace Finset.univ A (fun i => (hA i).1)
  refine ⟨∑ i, A i, hClass, hSum.trans (Finset.sum_congr rfl fun i _ => (hA i).2), fun x => ?_⟩
  let y (i : ι) : V i := (V i).orthogonalProjectionOnto x
  let F (i : ι) (g : H) : V i :=
    f (g : G) • invariantSubmoduleRepresentation π (V i) (hV i) (g : G) (y i)
  have hF (i : ι) : Integrable (F i) μ := (hTintegral i (y i)).1
  have hFunction (g : H) : (∑ i, (V i).subtypeL (F i g)) = f (g : G) • π (g : G) x := by
    change (∑ i, f (g : G) • π (g : G) (y i : E)) = _
    rw [← Finset.smul_sum, ← map_sum]
    rw [show (∑ i, (y i : E)) = x from hOrthogonal.sum_projection_of_mem_iSup x
      (hSpan.symm ▸ Submodule.mem_top)]
  have hIntegrable (i : ι) : Integrable (fun g => (V i).subtypeL (F i g)) μ :=
    (V i).subtypeL.integrable_comp (hF i)
  refine ⟨?_, ?_⟩
  · simpa only [hFunction] using integrable_finsetSum Finset.univ (fun i _ => hIntegrable i)
  · simp_rw [← hFunction]
    rw [integral_finsetSum Finset.univ (fun i _ => hIntegrable i)]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (V i).subtypeL (T i (y i)) = _
    rw [(hTintegral i (y i)).2]
    exact ((V i).subtypeL.integral_comp_comm (hF i)).symm

end Trace

universe u v w

namespace HilbertRepresentation

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- Restrict the action of a Hilbert representation to a closed invariant subspace. -/
def closedInvariantSubmodule (π : HilbertRepresentation.{v, w} G)
    (V : Submodule ℂ π.Space) (hClosed : IsClosed (V : Set π.Space))
    (hV : ∀ g (x : V), π.action g x ∈ V) : HilbertRepresentation.{v, w} G where
  Space := V
  completeSpace := hClosed.completeSpace_coe
  action := invariantSubmoduleRepresentation π.action V hV
  continuous_action := isContinuousRepresentation_invariantSubmodule π.action V hV π.continuous_action

end HilbertRepresentation

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- Summing the regular characters of a finite orthogonal decomposition gives a
regular character of the whole representation. -/
theorem isRegularCharacterFunction_sum_of_orthogonalFamily
    {ι : Type*} [Fintype ι] (π : HilbertRepresentation.{v, w} G)
    (V : ι → Submodule ℂ π.Space) (hClosed : ∀ i, IsClosed (V i : Set π.Space))
    (hV : ∀ i g (x : V i), π.action g x ∈ V i)
    (hOrthogonal : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ))
    (hSpan : (⨆ i, V i) = ⊤)
    (χ : R.splitComponent →* ℂˣ) (μ : Measure R.zeroGroup)
    (Θ : ι → R.zeroGroup → ℂ)
    (hΘ : ∀ i, IsRegularCharacterFunction (π.closedInvariantSubmodule (V i) (hClosed i) (hV i))
      χ μ (Θ i)) :
    IsRegularCharacterFunction π χ μ (fun g => ∑ i, Θ i g) := by
  let (i : ι) : CompleteSpace (V i) := (hClosed i).completeSpace_coe
  refine ⟨continuousOn_finsetSum _ (fun i _ => (hΘ i).1), fun f hf => ?_, fun f hf => ?_⟩
  · simp_rw [Finset.mul_sum]
    exact integrable_finsetSum Finset.univ fun i _ => (hΘ i).2.1 f hf
  · simp_rw [Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun i _ => (hΘ i).2.1 f hf)]
    exact hasTraceOn_sum_of_orthogonalFamily π.action V hV hOrthogonal hSpan R.zeroGroup μ f _
      (fun i => (hΘ i).2.2 f hf)

end Langlands.RealReductive
