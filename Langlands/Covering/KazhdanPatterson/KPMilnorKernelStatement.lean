import Langlands.Covering.BrylinskiDeligne.MatsumotoKernel
import Langlands.Covering.KazhdanPatterson.HilbertPushoutCovers

/-! # The higher-rank type A Matsumoto input for Kazhdan–Patterson covers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne KTheory

universe u

/-- Matsumoto, Corollary 5.11, for the standard type A Steinberg projection
    onto the special linear group in rank at least two over an infinite field. -/
def KPMilnorKernelStatement : Prop :=
  ∀ (F : Type u) [Field F] [Infinite F] (r : ℕ),
    SteinbergGroup.HasMatsumotoKernel (typeASteinbergProjection (r + 2) F)
      (Set.range (TypeARoot.simple (m := r + 2))) (MilnorK2.symbol F)

/-- If the type A Steinberg kernel is identified with the Milnor symbol
    group, the quotient by torus defects maps injectively to the actual
    special linear group. This supplies the descent input for adelic lifts. -/
theorem typeATorusQuotientProjection_injective_of_milnorKernel
    {F : Type u} [Field F] {r : ℕ}
    (h : SteinbergGroup.HasMatsumotoKernel (typeASteinbergProjection (r + 2) F)
      (Set.range (TypeARoot.simple (m := r + 2))) (MilnorK2.symbol F)) :
    Function.Injective (typeATorusQuotientProjection (r + 2) F) := by
  let p := typeASteinbergProjection (r + 2) F
  let q := SteinbergGroup.toTorusDefectQuotient (F := F) (typeASteinbergData (r + 2))
  obtain ⟨_, e, he⟩ := h
  let ψ := q.comp (p.ker.subtype.comp e.toMonoidHom)
  have hψ (a b : Fˣ) : ψ (MilnorK2.symbol F a b) = 1 := by
    change q (e (MilnorK2.symbol F a b)).val = 1
    let i : Fin (r + 2) := 0
    rw [he (TypeARoot.simple i) ⟨i, rfl⟩]
    apply MonoidHom.mem_ker.mp
    rw [show q = SteinbergGroup.toTorusDefectQuotient (typeASteinbergData (r + 2)) from rfl,
      SteinbergGroup.ker_toTorusDefectQuotient]
    exact Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨TypeARoot.simple i,
      Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_singleton _⟩⟩⟩)
  have hTensor (x : MilnorK2.UnitTensor F) : ψ (MilnorK2.ofTensor F (Multiplicative.ofAdd x)) = 1 := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simpa only [MilnorK2.symbol_apply, ofMul_toMul] using hψ a.toMul b.toMul
    | add a b ha hb => rw [ofAdd_add, map_mul, map_mul, ha, hb, mul_one]
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := SteinbergGroup.toTorusDefectQuotient_surjective (typeASteinbergData (r + 2)) x
  have hy : y ∈ p.ker := by
    change typeASteinbergProjection (r + 2) F y = 1
    rw [typeASteinbergProjection_eq_comp, MonoidHom.comp_apply]
    exact hx
  obtain ⟨z, hz⟩ := e.surjective ⟨y, hy⟩
  have hq : ψ z = q y := congrArg (fun w : p.ker => q w.val) hz
  obtain ⟨t, rfl⟩ := MilnorK2.ofTensor_surjective z
  have ht := hTensor t.toAdd
  rw [ofAdd_toAdd, hq] at ht
  exact ht

end Langlands.KazhdanPatterson
