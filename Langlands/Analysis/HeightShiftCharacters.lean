import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # Exponential tests on tuples of complex exponents -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Analysis

variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
local notation "Z" => (Fin r → ℂ)
local notation "W" => Equiv.Perm (Fin r)

/-- The factor on an exponential under height translation. -/
def heightShiftCharacter (y : V) (s : Z) : ℂ := Complex.exp (-(∑ i, s i * y i))

theorem heightShiftCharacter_add (y t : V) :
    heightShiftCharacter (y + t) = heightShiftCharacter y * heightShiftCharacter t := by
  funext s
  simp only [heightShiftCharacter, Pi.add_apply, Complex.ofReal_add, mul_add,
    Finset.sum_add_distrib, neg_add, Complex.exp_add, Pi.mul_apply]

/-- Finite linear combinations of translation factors, with pointwise product. -/
def heightShiftAlgebra (r : ℕ) : Subalgebra ℂ ((Fin r → ℂ) → ℂ) :=
  let A := Submodule.span ℂ (Set.range (@heightShiftCharacter r))
  A.toSubalgebra (by
    apply Submodule.subset_span
    exact ⟨0, by ext; simp [heightShiftCharacter]⟩) (by
    intro f g hf hg
    induction hf using Submodule.span_induction with
    | zero => rw [zero_mul]; exact A.zero_mem
    | add f k _ _ ih ik => rw [add_mul]; exact A.add_mem ih ik
    | smul c f _ ih => rw [smul_mul_assoc]; exact A.smul_mem c ih
    | mem f h =>
      obtain ⟨y, rfl⟩ := h
      induction hg using Submodule.span_induction with
      | zero => rw [mul_zero]; exact A.zero_mem
      | add g k _ _ ih ik => rw [mul_add]; exact A.add_mem ih ik
      | smul c g _ ih => rw [mul_smul_comm]; exact A.smul_mem c ih
      | mem g h =>
        obtain ⟨z, rfl⟩ := h
        exact Submodule.subset_span ⟨y + z, heightShiftCharacter_add y z⟩)

theorem heightShiftCharacter_mem (y : V) : heightShiftCharacter y ∈ heightShiftAlgebra r :=
  Submodule.subset_span (Set.mem_range_self y)

theorem heightShiftCharacter_separates {s z : Z} (hne : s ≠ z) :
    ∃ y : V, heightShiftCharacter y s ≠ heightShiftCharacter y z := by
  by_contra! h
  apply hne
  funext i
  have he : (fun t : ℝ => Complex.exp (-s i * t)) = fun t : ℝ => Complex.exp (-z i * t) := by
    funext t
    simpa [heightShiftCharacter, Pi.single_apply, apply_ite Complex.ofReal, mul_ite] using h (Pi.single i t)
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    change HasDerivAt Complex.ofRealCLM 1 0
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have hs := (hd.const_mul (-s i)).cexp
  rw [he] at hs
  simpa using hs.unique ((hd.const_mul (-z i)).cexp)

private theorem interpolate_heightShift {s : Z} (T : Finset (Fin r → ℂ)) (hs : s ∉ T) :
    ∃ f ∈ heightShiftAlgebra r, f s = 1 ∧ ∀ z ∈ T, f z = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | @insert z T _ ih =>
    simp only [Finset.mem_insert, not_or] at hs
    obtain ⟨f, hf, he, hz⟩ := ih hs.2
    obtain ⟨y, hy⟩ := heightShiftCharacter_separates hs.1
    let a := heightShiftCharacter y
    let b := fun u => (a s - a z)⁻¹ * (a u - a z)
    have hb : b ∈ heightShiftAlgebra r := (heightShiftAlgebra r).smul_mem
      ((heightShiftAlgebra r).sub_mem (heightShiftCharacter_mem y)
        ((heightShiftAlgebra r).algebraMap_mem (a z))) (a s - a z)⁻¹
    refine ⟨f * b, mul_mem hf hb, ?_, ?_⟩
    · rw [Pi.mul_apply, he, one_mul]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hy)
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simp [b]
    · simp [hz u hu]

/-- Sum over all permutations, counting every permutation even at repeated entries. -/
def heightOrbitSum (y : V) (s : Z) : ℂ := ∑ e : W, heightShiftCharacter y (s ∘ e)

/-- The symmetric sums determine the tuple up to permutation. -/
theorem exists_perm_of_heightOrbitSum_eq {z s : Z}
    (he : ∀ y, heightOrbitSum y z = heightOrbitSum y s) : ∃ e : W, z ∘ e = s := by
  classical
  have hall (f : Z → ℂ) (hf : f ∈ heightShiftAlgebra r) :
      ∑ e : W, f (z ∘ e) = ∑ e : W, f (s ∘ e) := by
    change f ∈ Submodule.span ℂ (Set.range (@heightShiftCharacter r)) at hf
    induction hf using Submodule.span_induction with
    | mem f h => obtain ⟨y, rfl⟩ := h; exact he y
    | zero => simp
    | add f g _ _ ih ik => simp only [Pi.add_apply, Finset.sum_add_distrib, ih, ik]
    | smul c f _ ih => simp only [Pi.smul_apply, ← Finset.smul_sum, ih]
  by_contra! hn
  let T := (Finset.univ.image fun e : W => z ∘ e) ∪ (Finset.univ.image fun e : W => s ∘ e)
  obtain ⟨f, hf, hfs, hfT⟩ := interpolate_heightShift (s := s) (T.erase s) (by simp)
  have hz (e : W) : f (z ∘ e) = 0 := hfT _ (Finset.mem_erase.mpr
    ⟨hn e, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩)
  have hs (e : W) : f (s ∘ e) = if s ∘ e = s then 1 else 0 := by
    split_ifs with he
    · rw [he, hfs]
    exact hfT _ (Finset.mem_erase.mpr
      ⟨he, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩)
  have h := hall f hf
  simp only [hz, hs, Finset.sum_const_zero, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, eq_comm (a := (0 : ℂ)), Nat.cast_eq_zero, Finset.card_eq_zero] at h
  have hm : (1 : W) ∈ Finset.univ.filter (fun e : W => s ∘ e = s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [h] at hm
  exact Finset.notMem_empty _ hm

theorem heightOrbitSum_mem (y : V) : heightOrbitSum y ∈ heightShiftAlgebra r := by
  have he : heightOrbitSum y = ∑ e : W, heightShiftCharacter (y ∘ e.symm) := by
    funext z
    rw [heightOrbitSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold heightShiftCharacter
    congr 2
    exact Fintype.sum_equiv e _ _ fun i => by simp
  rw [he]
  exact sum_mem fun _ _ => heightShiftCharacter_mem _

end Langlands.Analysis
