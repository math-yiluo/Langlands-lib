import Langlands.Endoscopy.Real.ProductRealCoroot

/-! # The second moment of the positive roots in frame coordinates -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape}

variable {V : Type w} [AddCommGroup V] [Module ℝ V]

/-- Apply the sum of the rank one tensors of the positive roots to a functional. -/
def rootMoment (Q : Finset V) (E : V →ₗ[ℝ] ℝ) : V := ∑ β ∈ Q, E β • β

def momentFactor (s : Shape) : ℕ := 4 * (s.NO % 2) + 2 * (s.NO / 2 - 1)

theorem momentFactor_pos (j : Index s) (r : RootAt j) : 0 < momentFactor s := by
  have h := j.isLt
  unfold momentFactor
  rcases r with a|⟨i,b⟩
  · have := a.isLt; omega
  · have := i.isLt; omega

omit [Module ℝ V] in
private theorem sum_pairs (f : Index s → V) :
    (∑ j : Index s, ∑ i : Fin j.val, (f j + f (i.castLE j.isLt.le))) =
      (s.NO / 2 - 1) • ∑ j, f j := by
  have h (j : Index s) : (∑ i : Fin j.val, f (i.castLE j.isLt.le)) =
      ∑ i : Index s, if i < j then f i else 0 := by
    refine Fintype.sum_of_injective _ (Fin.castLE_injective j.isLt.le) _ _ ?_ ?_
    · intro i hi
      exact ite_eq_right fun hij => hi ⟨⟨i.val,hij⟩,rfl⟩
    · intro i
      exact (ite_eq_left (show i.castLE j.isLt.le < j from i.isLt)).symm
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h]
  rw [Finset.sum_comm (f := fun j i : Index s => if i < j then f i else 0),
    ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Finset.univ.filter (fun j : Index s => i < j) = Finset.Ioi i := by ext; simp
  rw [← Finset.sum_filter, hi, Finset.sum_const, Fin.card_Ioi, ← add_smul,
    Nat.add_sub_of_le (by have := i.isLt; omega)]

private theorem moment_pair (E : V →ₗ[ℝ] ℝ) (x y : V) :
    E (x + y) • (x + y) + E (x - y) • (x - y) = 2 • (E x • x + E y • y) := by
  rw [map_add, map_sub, two_smul, add_smul, sub_smul]
  simp only [smul_add, smul_sub]
  abel

private theorem moment_double (E : V →ₗ[ℝ] ℝ) (x : V) :
    E (x + x) • (x + x) = 4 • (E x • x) := by
  rw [map_add, add_smul, smul_add]
  abel

namespace Frame
variable (F : Frame R 𝔥 P s)

theorem long (j : Index s) (a : Fin (s.NO % 2)) :
    (F.index ⟨j,.inl a⟩).val = F.form j + F.form j := by
  ext X
  rw [F.value, rootValue, two_mul, LinearMap.add_apply]

theorem plus (j : Index s) (i : Fin j.val) :
    (F.index ⟨j,.inr (i,true)⟩).val = F.form j + F.form (i.castLE j.isLt.le) := by
  ext X
  rw [F.value, rootValue, LinearMap.add_apply]

theorem minus (j : Index s) (i : Fin j.val) :
    (F.index ⟨j,.inr (i,false)⟩).val = F.form j - F.form (i.castLE j.isLt.le) := by
  ext X
  rw [F.value, rootValue, LinearMap.sub_apply]


private theorem moment_at (E : (𝔥 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ) (j : Index s) :
    (∑ r : RootAt j, E (F.index ⟨j,r⟩).val • (F.index ⟨j,r⟩).val) =
      (s.NO % 2) • (4 • (E (F.form j) • F.form j)) +
        2 • ∑ i : Fin j.val, (E (F.form j) • F.form j +
          E (F.form (i.castLE j.isLt.le)) • F.form (i.castLE j.isLt.le)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, F.long, F.plus, F.minus, moment_double, moment_pair,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.smul_sum]

theorem moment (E : (𝔥 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ) : rootMoment P E =
    momentFactor s • ∑ j : Index s, E (F.form j) • F.form j := by
  have he : rootMoment P E = ∑ j : Index s, ∑ r : RootAt j,
      E (F.index ⟨j,r⟩).val • (F.index ⟨j,r⟩).val := by
    rw [rootMoment, ← Finset.sum_coe_sort, ← Fintype.sum_sigma']
    exact Fintype.sum_equiv F.index.symm _ _ fun α => by rw [Equiv.apply_symm_apply]
  rw [he]
  simp only [F.moment_at]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
  rw [sum_pairs (fun j => E (F.form j) • F.form j), momentFactor, add_smul,
    Nat.mul_comm 4, mul_smul, mul_smul]

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
