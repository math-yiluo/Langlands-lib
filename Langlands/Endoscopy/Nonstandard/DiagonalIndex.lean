import Langlands.Endoscopy.Nonstandard.RelativeIndex
import Mathlib.Data.ZMod.QuotientGroup

/-! # Relative index under diagonal changes of generators -/

namespace Langlands.Endoscopy.Nonstandard

open AddSubgroup

variable {ι V : Type*} [Fintype ι] [AddCommGroup V]

private theorem integralDiagonalIndex (v : ι → V) (hv : LinearIndependent ℤ v)
    (n : ι → ℤ) (hn : ∀ i, 0 < n i) :
    let A := (Submodule.span ℤ (Set.range v)).toAddSubgroup
    let C := (Submodule.span ℤ (Set.range fun i => n i • v i)).toAddSubgroup
    C ≤ A ∧ C.IsFiniteRelIndex A ∧ (C.relIndex A : ℚ) = ∏ i, (n i : ℚ) := by
  intro A C
  let f := Fintype.linearCombination ℤ v
  have hr : A = f.toAddMonoidHom.range := by
    rw [← LinearMap.range_toAddSubgroup, Fintype.range_linearCombination]
  have hC (x : V) : x ∈ C ↔ ∃ c : ι → ℤ, f (fun i => c i * n i) = x := by
    change x ∈ Submodule.span ℤ _ ↔ _
    simp only [Submodule.mem_span_range_iff_exists_fun, f, Fintype.linearCombination_apply,
      mul_smul]
  have hpi : C.comap f.toAddMonoidHom = pi Set.univ (fun i => zmultiples (n i)) := by
    ext c
    rw [mem_comap, hC, mem_pi]
    simp only [f, LinearMap.toAddMonoidHom_coe, hv.fintypeLinearCombination_injective.eq_iff,
      funext_iff, Set.mem_univ, forall_true_left, mem_zmultiples_iff, zsmul_eq_mul, Int.cast_id]
    rw [Classical.skolem]
  have hi : C.relIndex A = ∏ i, (n i).natAbs := by
    rw [hr, ← index_comap, hpi, index_pi]
    simp only [Int.index_zmultiples]
  refine ⟨?_, ⟨?_⟩, ?_⟩
  · rw [hr]
    intro x hx
    obtain ⟨c, hc⟩ := (hC x).mp hx
    exact ⟨_, hc⟩
  · rw [hi]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Int.natAbs_ne_zero.mpr (hn i).ne'
  · rw [hi, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [Nat.cast_natAbs, abs_of_pos (hn i)]

/-- In independent rational coordinates the index of the unscaled lattice relative to the
scaled one is the product of the positive diagonal entries. -/
theorem diagonalIndex [Module ℚ V] (v : ι → V) (hv : LinearIndependent ℚ v)
    (b : ι → ℚ) (hb : ∀ i, 0 < b i) :
    let A := (Submodule.span ℤ (Set.range v)).toAddSubgroup
    let B := (Submodule.span ℤ (Set.range fun i => b i • v i)).toAddSubgroup
    B.Commensurable A ∧ relativeIndex A B = ∏ i, b i := by
  intro A B
  have hw : LinearIndependent ℚ (fun i => b i • v i) :=
    hv.units_smul fun i => Units.mk0 (b i) (hb i).ne'
  obtain ⟨hCA, hA, hnum⟩ := integralDiagonalIndex v (hv.restrict_scalars' ℤ)
    (fun i => (b i).num) (fun i => Rat.num_pos.mpr (hb i))
  have hd := integralDiagonalIndex _ (hw.restrict_scalars' ℤ) (fun i => ((b i).den : ℤ))
    (fun i => Int.natCast_pos.mpr (b i).pos)
  have he (i : ι) : ((b i).den : ℤ) • b i • v i = (b i).num • v i := by
    rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul]
  simp only [he, Int.cast_natCast] at hd
  obtain ⟨hCB, hB, hden⟩ := hd
  have hc : B.Commensurable A :=
    ⟨⟨mt (relIndex_eq_zero_of_le_left hCB) hA.relIndex_ne_zero⟩,
     ⟨mt (relIndex_eq_zero_of_le_left hCA) hB.relIndex_ne_zero⟩⟩
  refine ⟨hc, ?_⟩
  rw [(relativeIndex_formula V A B hc.symm).2 _ hCA hCB hA hB, hnum, hden,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (b i).num_div_den

end Langlands.Endoscopy.Nonstandard
