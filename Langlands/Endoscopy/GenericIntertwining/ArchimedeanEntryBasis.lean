import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCoordinateHaar
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Real coordinates selected from a redundant array of entries -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Module
open scoped ENNReal

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

/-- Every entry is zero or reads a single axis with sign. -/
def SignedEntries {V J I : Type*} [AddCommGroup V] [Module ℝ V]
    (e : J → Dual ℝ V) (v : I → V) : Prop :=
  ∀ j i, e j (v i) ≠ 0 → |e j (v i)| = 1 ∧ ∀ k, e j (v k) ≠ 0 → k = i

namespace SignedEntries

section Linear
variable {V J I K : Type*} [AddCommGroup V] [Module ℝ V] {e : J → Dual ℝ V}
  {v : I → V}

theorem comp (hv : SignedEntries e v) {g : K → I} (hg : Function.Injective g) :
    SignedEntries e (v ∘ g) := by
  intro j i hi
  exact ⟨(hv j _ hi).1, fun k hk => hg ((hv j _ hi).2 _ hk)⟩

theorem of_abs {U L : Type*} [AddCommGroup U] [Module ℝ U] {d : L → Dual ℝ U} {w : I → U}
    (hv : SignedEntries e v) (h : ∀ l, ∃ j, ∀ i, |d l (w i)| = |e j (v i)|) :
    SignedEntries d w := by
  intro l i hi
  obtain ⟨j,hj⟩ := h l
  have hn (k : I) (hk : d l (w k) ≠ 0) : e j (v k) ≠ 0 := by
    intro he
    exact hk (abs_eq_zero.mp ((hj k).trans (by rw [he, abs_zero])))
  exact ⟨(hj i).trans (hv j i (hn i hi)).1, fun k hk => (hv j i (hn i hi)).2 k (hn k hk)⟩

private theorem of_cube (A : Basis I ℝ V) (p : I → J) (hp : ∀ i x, e (p i) x = A.repr x i)
    (hc : ∀ x, ∃ y, ∀ j, e j y = e j x ^ 3) : SignedEntries e A := by
  classical
  have cube (x : V) (h : ∀ i, A.repr x i = (A.repr x i)^3) (j : J) : e j x = e j x ^ 3 := by
    obtain ⟨y,hy⟩ := hc x
    have hxy : x = y := A.ext_elem_iff.mpr fun i => by
      rw [← hp, ← hp, hy, hp, ← h]
    exact (congrArg (e j) hxy).trans (hy j)
  have self (i : I) (j : J) : e j (A i) = e j (A i)^3 := by
    apply cube
    intro k
    by_cases hk : i = k <;> simp [Basis.repr_self, hk]
  intro j i hi
  have hs : e j (A i) * e j (A i) = 1 := by
    apply mul_left_cancel₀ hi
    linear_combination -(self i j)
  refine ⟨(abs_eq_iff_mul_self_eq (b := (1 : ℝ))).mpr (by rw [hs, one_mul]) |>.trans abs_one, ?_⟩
  intro k hk
  by_contra hki
  have ha := cube (A i + A k) (by
    intro l
    by_cases hl : i = l
    · subst l
      simp [Basis.repr_self, hki]
    by_cases hl' : k = l <;> simp [Basis.repr_self, hl, hl']) j
  have hb := cube (A i - A k) (by
    intro l
    by_cases hl : i = l
    · subst l
      simp [Basis.repr_self, hki]
    by_cases hl' : k = l <;> norm_num [Basis.repr_self, hl, hl']) j
  rw [map_add] at ha
  rw [map_sub] at hb
  apply hk
  linear_combination (hb - ha + 2 * self k j) / 6 - e j (A k) * hs

/-- Cubing the entries preserves a real subspace cut out by zeros and signed identifications.
Conversely, cubing suffices to extract independent entries with no volume factors. -/
theorem exists_basis [FiniteDimensional ℝ V]
    (he : ∀ x, (∀ j, e j x = 0) → x = 0) (hc : ∀ x, ∃ y, ∀ j, e j y = e j x ^ 3) :
    ∃ A : Basis (Fin (finrank ℝ V)) ℝ V, SignedEntries e A := by
  classical
  obtain ⟨ι,p,_,hspan,hli⟩ := exists_linearIndependent' ℝ e
  have ht : ⊤ ≤ Submodule.span ℝ (Set.range (e ∘ p)) := by
    rw [hspan]
    intro f _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    rw [he x (fun j => ((Submodule.mem_iInf _).mp hx j : e j x = 0))]
    exact Submodule.zero_mem _
  let D := Basis.mk hli ht
  let : Fintype ι := FiniteDimensional.fintypeBasisIndex D
  let A := D.dualBasis.map (Module.evalEquiv ℝ V).symm
  have hp (i : ι) (x : V) : e (p i) x = A.repr x i := by
    change _ = D.dualBasis.repr (Module.evalEquiv ℝ V x) i
    rw [Basis.dualBasis_repr, Module.evalEquiv_apply, Module.Dual.eval_apply]
    simp only [D, Basis.mk_apply, Function.comp_apply]
  refine ⟨A.reindex (A.indexEquiv (Module.finBasis ℝ V)), ?_⟩
  rw [Basis.coe_reindex]
  exact (of_cube A p hp hc).comp (A.indexEquiv (Module.finBasis ℝ V)).symm.injective

variable [Fintype I] [Fintype K] {A : Basis I ℝ V} {D : Basis K ℝ V}

theorem read (hA : SignedEntries e A) {j i} (hi : e j (A i) ≠ 0) (x : V) :
    e j x = A.repr x i * e j (A i) := by
  classical
  calc
    e j x = e j (∑ k, A.repr x k • A k) := by rw [A.sum_repr]
    _ = _ := by
      rw [map_sum, Finset.sum_eq_single i, map_smul, smul_eq_mul]
      · intro k _ hk
        have hz : e j (A k) = 0 := Classical.byContradiction fun h => hk ((hA j i hi).2 k h)
        rw [map_smul, hz, smul_zero]
      · simp

/-- The choice of independent entries determines the axes up to order and signs. -/
theorem match_basis (he : ∀ x, (∀ j, e j x = 0) → x = 0)
    (hA : SignedEntries e A) (hD : SignedEntries e D) (i : I) :
    ∃ s : ℝˣ, |(s : ℝ)| = 1 ∧ (s : ℝ) • A i ∈ Set.range D := by
  classical
  obtain ⟨j,hj⟩ := not_forall.mp (mt (he (A i)) (A.ne_zero i))
  obtain ⟨k,hk⟩ : ∃ k, e j (D k) ≠ 0 := by
    by_contra! h
    apply hj
    calc
      e j (A i) = e j (∑ k, D.repr (A i) k • D k) := by rw [D.sum_repr]
      _ = 0 := by simp only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]
  have hs := (hD j k hk).1
  rw [hA.read hj, abs_mul, (hA j i hj).1, mul_one] at hs
  have hn : D.repr (A i) k ≠ 0 := by
    intro hz
    exact hj ((hD.read hk (A i)).trans (by rw [hz, zero_mul]))
  refine ⟨Units.mk0 (A.repr (D k) i) (by intro hh; simp [hh] at hs), hs, k, ?_⟩
  apply sub_eq_zero.mp
  apply he
  intro l
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
  by_cases ha : e l (A i) = 0
  · have hd : e l (D k) = 0 := by
      by_contra hd
      exact mul_ne_zero hn hd ((hD.read hd (A i)).symm.trans ha)
    rw [ha, hd, mul_zero]
  exact hA.read ha _

end Linear

variable {E J I K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Fintype I] [Fintype K] {e : J → Dual ℝ E}
  {A : Basis I ℝ E} {D : Basis K ℝ E}

theorem addHaar_eq (he : ∀ x, (∀ j, e j x = 0) → x = 0)
    (hA : SignedEntries e A) (hD : SignedEntries e D) : A.addHaar = D.addHaar := by
  choose s hs hu using match_basis he hA hD
  let l := ContinuousLinearEquiv.refl ℝ E
  have hm := CoordinateHaar.map_addHaar (A.unitsSMul s) A l (Equiv.refl I)
  have hf := CoordinateHaar.factor_of_units (A.unitsSMul s) A l (Equiv.refl I) s (by
    intro i
    simp only [Equiv.refl_symm, Equiv.refl_apply, Basis.unitsSMul_apply, Units.smul_def]
    rfl)
  rw [hf] at hm
  have ha : (A.unitsSMul s).addHaar = A.addHaar := by simpa [l, hs] using hm
  rw [← ha]
  apply RootBases.addHaar_eq_of_subset
  intro i
  rw [Basis.unitsSMul_apply, Units.smul_def]
  exact hu i

end SignedEntries
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
