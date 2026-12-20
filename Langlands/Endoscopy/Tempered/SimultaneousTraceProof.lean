import Langlands.Endoscopy.Tempered.SimultaneousTraceStatement
import Langlands.Endoscopy.Tempered.SimultaneousTestsProof

/-! # From the integrated block matrices to finite-rank tensor traces -/

noncomputable section
open scoped Classical TensorProduct
open MeasureTheory
namespace Langlands.Endoscopy.Tempered
universe x c g v f h s a w y k r d b e
namespace Simultaneous

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Module.End ℂ V}

/-- Recover the operator itself, as well as the diagonal sum, from a finite expansion. -/
private theorem rankOneExpansion {n : ℕ} (u : Fin n → V) (ℓ : Fin n → Module.Dual ℂ V)
    (image : ∀ t, A t = ∑ j, ℓ j (A t) • u j) :
    ∃ T : finiteRankEnd V, T.val = A ∧ FiniteRankEnd.trace T = ∑ j, ℓ j (A (u j)) := by
  refine ⟨∑ j, FiniteRankEnd.rankOne ((ℓ j).comp A) (u j), ?_, ?_⟩
  · ext t
    simp only [Submodule.coe_sum, LinearMap.sum_apply, FiniteRankEnd.rankOne_apply,
      LinearMap.comp_apply]
    exact (image t).symm
  · simp only [map_sum, FiniteRankEnd.trace_rankOne, LinearMap.comp_apply]

/-- Recovering the same operator suffices even when the dimensions differ. -/
theorem hasFiniteTrace_of_trace {z : ℂ} (T : finiteRankEnd V) (hT : T.val = A)
    (hz : FiniteRankEnd.trace T = z) : HasFiniteTrace A z := by
  refine ⟨⟨T, hT, hz⟩, ?_⟩
  intro n u ℓ image
  obtain ⟨U, hU, htr⟩ := rankOneExpansion u ℓ image
  have eq : U = T := Subtype.ext (hU.trans hT.symm)
  exact htr.symm.trans ((congrArg FiniteRankEnd.trace eq).trans hz)
end

variable {F : Type f} {H : Space F} {X : Type x} {L : Lifts.{x,c} X}

theorem Model.hasFiniteTrace (M : Model H) (p : F) :
    HasFiniteTrace (M.R.comp (M.action p)) (M.block p).matrix.trace := by
  obtain ⟨T, hT, htr⟩ := rankOneExpansion (A := M.R.comp (M.action p))
    (M.basis p) (M.dual p) (M.image p)
  apply hasFiniteTrace_of_trace T hT
  rw [htr, Matrix.trace]
  exact Finset.sum_congr rfl fun j _ => (M.entry p j j).symm

private theorem modelValues (M : Model H) (p : F) :
    HasFiniteTrace ((M.evaluation p).R.comp (M.evaluation p).action) (M.block p).matrix.trace ∧
    Integrable (M.evaluation p).integrand (M.evaluation p).μ ∧
    (∫ y, (M.evaluation p).integrand y ∂(M.evaluation p).μ) = (M.block p).matrix.trace := by
  refine ⟨M.hasFiniteTrace p, ?_⟩
  simp only [Model.evaluation, Finset.mul_sum]
  have hi := fun (j : Fin (M.size p)) (_ : j ∈ Finset.univ) => M.integrable p j (M.basis p j)
  exact ⟨integrable_finsetSum _ hi, integral_finsetSum _ hi⟩

private theorem tensorValues {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → Evaluation) (B : I → Block)
    (values : ∀ j, HasFiniteTrace ((E j).R.comp (E j).action) (B j).matrix.trace ∧
      Integrable (E j).integrand (E j).μ ∧
      (∫ y, (E j).integrand y ∂(E j).μ) = (B j).matrix.trace) :
    TensorTrace E (tensor B).trace := by
  rw [trace_tensor B]
  refine ⟨?_, ?_, ?_⟩
  · choose U hU tr using fun j => (values j).1.1
    apply hasFiniteTrace_of_trace (FiniteRankEnd.piTensorMap U)
    · rw [FiniteRankEnd.piTensorMap_val, ← PiTensorProduct.map_comp]
      exact congrArg PiTensorProduct.map (funext hU)
    · rw [FiniteRankEnd.trace_piTensorMap]
      exact Finset.prod_congr rfl fun j _ => tr j
  · intro C hC
    rw [trace_tensor C]
    apply Finset.prod_congr rfl
    intro j _
    obtain ⟨u, ℓ, image, entries⟩ := hC j
    exact (Finset.sum_congr rfl (fun k _ => entries k k)).trans
      ((values j).1.2 _ u ℓ image)
  · intro hσ
    refine ⟨Integrable.fintype_prod_dep (fun j => (values j).2.1), ?_⟩
    rw [integral_fintype_prod_eq_prod (fun j => (E j).integrand)]
    exact Finset.prod_congr rfl fun j _ => (values j).2.2

theorem Family.tensorTrace (D : Family L F) (i : X) (m : D.Source) (T : Finset D.W) :
    TensorTrace (D.evaluations i m T) (D.operator i m T) := by
  apply tensorValues (D.evaluations i m T) (D.blocks i m T)
  rintro (((_ | j) | j) | j)
  · exact modelValues _ m.f
  · exact modelValues _ (m.p j)
  · exact modelValues _ (m.t j)
  · exact modelValues _ (m.away j.val)

/-- The actual comparison value can be computed on any larger set of places where
all newly inserted basic operators have trace one for this component. -/
theorem Family.tensorTrace_of_subset (D : Family L F) (i : X) (z : D.Test) (T : Finset D.W)
    (sub : z.extra ⊆ T)
    (unit : ∀ j ∈ T, j ∉ z.extra → ((D.away j).block i (D.basic j)).matrix.trace = 1) :
    TensorTrace (D.evaluations i z.src T) (D.comparison.operatorTerm i z) := by
  have eq : D.operator i z.src z.extra = D.operator i z.src T := by
    rw [D.products.1, D.products.1]
    congr 1
    apply Finset.prod_subset sub
    intro j hj hj'
    rw [z.offSource j hj']
    exact unit j hj hj'
  change TensorTrace _ (D.operator i z.src z.extra)
  rw [eq]
  exact D.tensorTrace i z.src T

end Simultaneous

theorem simultaneousTrace : SimultaneousTraceStatement.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} :=
  ⟨fun M p => M.hasFiniteTrace p, fun D i => ⟨D.tensorTrace i, D.tensorTrace_of_subset i⟩⟩

end Langlands.Endoscopy.Tempered
