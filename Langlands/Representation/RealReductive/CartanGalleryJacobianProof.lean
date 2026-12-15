import Langlands.Representation.RealReductive.CartanGalleryJacobianStatement

open Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- A later positive direction has zero variation of every earlier parameter. -/
theorem cartanGalleryJacobian {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : CartanGalleryJacobianStatement R := by
  classical
  intro h B f W T D V J h0 hJ hs
  let E := fun j => B.b (W.order j).val
  let A' := fun j => LieAlgebra.ad ℂ R.complexLieAlgebra (E j)
  have he (i j : Fin W.n) (hij : i ≤ j) (hv : V i.val j = D.op i.val * A' j) :
      J i j = D.diag i * B.b.repr (E j) (W.order i).val := by
    rw [hJ, hv]
    exact D.variation i (E j) (basis_mem_supp B.b ((W.remaining i.val j).mpr hij))
  have hz (i j : Fin W.n) (hij : i < j) (hv : V i.val j = D.op i.val * A' j) : J i j = 0 := by
    have hn : (W.order j).val ≠ (W.order i).val :=
      fun h => hij.ne' (W.order.injective (Subtype.ext h))
    rw [he i j hij.le hv]
    simp [E, Module.Basis.repr_self, hn]
  have hv (j : Fin W.n) (k : ℕ) (hk : k ≤ j.val) : V k j = D.op k * A' j := by
    induction k with
    | zero => rw [D.start]; exact h0 j
    | succ k ih =>
      let i : Fin W.n := ⟨k, lt_trans (show k < j.val from hk) j.isLt⟩
      have hi := ih (Nat.le_of_succ_le hk)
      change V (i.val + 1) j = D.op (i.val + 1) * A' j
      rw [hs i j (hz i j hk hi), hi, D.step i, mul_assoc]
  have htri : J.IsLowerTriangular := fun {i j} hij => hz i j hij (hv j i.val (le_of_lt hij))
  have hd (i : Fin W.n) : J i i = D.diag i := by
    rw [he i i le_rfl (hv i i.val le_rfl)]
    simp [E]
  have heq : J.det = ∏ i, D.diag i := by
    rw [Matrix.det_of_isLowerTriangular J htri]
    exact Finset.prod_congr rfl fun i _ => hd i
  refine ⟨htri, hd, heq, ?_, ?_⟩
  · rw [heq]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => D.nonzero i
  · rw [heq, norm_prod]
    exact D.product

end Langlands.RealReductive
