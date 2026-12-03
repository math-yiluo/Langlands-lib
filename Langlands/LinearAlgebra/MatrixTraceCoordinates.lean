import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Matrix coordinates over the trace field of an irreducible action -/

noncomputable section

open Matrix

namespace Langlands.LinearAlgebra

variable {C n : Type*} [Field C] [Fintype n] [DecidableEq n]
  {I : Type*} [Fintype I] (b : Module.Basis I C (Matrix n n C))

/-- Take the traces of the products of a matrix with the given basis matrices. -/
def matrixBasisTraceMap : Matrix n n C →ₗ[C] (I → C) :=
  LinearMap.pi fun i => (Matrix.traceLinearMap n C C).comp (LinearMap.mulLeft C (b i))

theorem matrixBasisTraceMap_injective : Function.Injective (matrixBasisTraceMap b) := by
  intro X Y h
  have he : (Matrix.traceLinearMap n C C).comp (LinearMap.mulRight C X) =
      (Matrix.traceLinearMap n C C).comp (LinearMap.mulRight C Y) := by
    apply b.ext
    intro i
    exact congrFun h i
  ext i j
  have hij := LinearMap.congr_fun he (Matrix.single j i (1 : C))
  change (Matrix.single j i (1 : C) * X).trace =
    (Matrix.single j i (1 : C) * Y).trace at hij
  simpa only [Matrix.trace_single_mul, one_smul] using hij

private theorem matrixBasisTraceMap_sum (v : I → C) :
    matrixBasisTraceMap b (∑ j, v j • b j) =
      (fun i j => (b i * b j).trace : Matrix I I C) *ᵥ v := by
  funext i
  rw [map_sum, Finset.sum_apply]
  unfold Matrix.mulVec dotProduct
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul]
    exact mul_comm _ _

private theorem traceGram_injective :
    Function.Injective (Matrix.mulVec (fun i j => (b i * b j).trace : Matrix I I C)) := by
  intro v w h
  apply b.equivFun.symm.injective
  rw [b.equivFun_symm_apply, b.equivFun_symm_apply]
  apply (matrixBasisTraceMap_injective b)
  simpa only [matrixBasisTraceMap_sum] using h

variable {k H : Type*} [Field k] [Algebra k C] [Ring H] [Algebra k H]
  (ρ : H →ₐ[k] Matrix n n C) (K : IntermediateField k C)

/-- If the action spans the full matrix algebra and all its traces lie in `K`,
there is a basis drawn from the action in which all action matrices have
coordinates in `K`. -/
theorem exists_action_basis_coordinates_mem_traceField
    (hspan : Submodule.span C (Set.range ρ) = ⊤)
    (htrace : ∀ a : H, (ρ a).trace ∈ K) :
    ∃ (b : Module.Basis (Fin (Module.finrank C (Matrix n n C))) C (Matrix n n C)) (a : _ → H),
      (∀ i, ρ (a i) = b i) ∧ ∀ x : H, ∀ i, b.repr (ρ x) i ∈ K := by
  classical
  let J := Fin (Module.finrank C (Matrix n n C))
  let b₀ := Module.Basis.ofSpan hspan.ge
  let e := b₀.indexEquiv (Module.finBasis C (Matrix n n C))
  let b : Module.Basis J C (Matrix n n C) := b₀.reindex e
  have hb (i : J) : b i ∈ Set.range ρ := by
    apply Module.Basis.ofSpan_subset hspan.ge
    exact ⟨e.symm i, (b₀.reindex_apply e i).symm⟩
  choose a ha using hb
  refine ⟨b, a, ha, fun x i => ?_⟩
  let G : Matrix J J C := fun i j => (b i * b j).trace
  let G₀ : Matrix J J K := fun i j => ⟨G i j, by
    change (b i * b j).trace ∈ K
    rw [← ha, ← ha, ← map_mul]
    exact htrace _⟩
  let f : K →+* C := algebraMap K C
  have hf : Function.Injective f := (algebraMap K C).injective
  have hG : G₀.map f = G := rfl
  have hi : Function.Injective G₀.mulVec := by
    intro v w hvw
    have h : G *ᵥ (f ∘ v) = G *ᵥ (f ∘ w) := by
      funext j
      rw [← hG, ← RingHom.map_mulVec, ← RingHom.map_mulVec, hvw]
    exact funext fun j => hf (congrFun (traceGram_injective b h) j)
  have hs : Function.Surjective G₀.mulVec :=
    (LinearMap.injective_iff_surjective (f := G₀.mulVecLin)).mp hi
  let t (j : J) : K := ⟨(b j * ρ x).trace, by rw [← ha, ← map_mul]; exact htrace _⟩
  obtain ⟨v, hv⟩ := hs t
  have hsol : G *ᵥ (f ∘ v) = matrixBasisTraceMap b (ρ x) := by
    funext j
    rw [← hG, ← RingHom.map_mulVec, hv]
    rfl
  have hsol' : G *ᵥ (fun j => b.repr (ρ x) j) = matrixBasisTraceMap b (ρ x) := by
    conv_rhs => rw [← b.sum_repr (ρ x)]
    exact (matrixBasisTraceMap_sum b _).symm
  have hcoords := traceGram_injective b (hsol'.trans hsol.symm)
  exact (congrFun hcoords i).symm ▸ (v i).property

end Langlands.LinearAlgebra
