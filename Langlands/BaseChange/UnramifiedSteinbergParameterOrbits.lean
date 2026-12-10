import Langlands.Combinatorics.FiniteOccurrenceMatching
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Orbits of unramified Steinberg parameters with multiplicity -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open scoped BigOperators

private abbrev Parameter := ℕ × ℂˣ

private def orbitTerm (ζ : ℂˣ) (x : Parameter) (i : ℕ) : Parameter :=
  (x.1, ζ ^ i * x.2)

private def shift (ζ : ℂˣ) (x : Parameter) : Parameter :=
  (x.1, ζ * x.2)

private theorem shift_orbitTerm (ζ : ℂˣ) (x : Parameter) (i : ℕ) :
    shift ζ (orbitTerm ζ x i) = orbitTerm ζ x (i + 1) := by
  simp only [shift, orbitTerm, pow_succ', mul_assoc]

private def parameterOrbit (ζ : ℂˣ) (r : ℕ) (x : Parameter) : Multiset Parameter :=
  List.ofFn fun i : Fin r => orbitTerm ζ x i.val

private theorem ofFn_multiset_sum {α : Type*} {k : ℕ} (a : Fin k → α) :
    (List.ofFn a : Multiset α) = ∑ i, ({a i} : Multiset α) := by
  rw [← Multiset.sum_map_singleton (List.ofFn a : Multiset α)]
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn, Function.comp_apply]

private theorem ofFn_multiset_eq_of_equiv {α : Type*} {k l : ℕ}
    (a : Fin k → α) (b : Fin l → α) (e : Fin k ≃ Fin l) (h : ∀ i, a i = b (e i)) :
    (List.ofFn a : Multiset α) = List.ofFn b := by
  rw [ofFn_multiset_sum, ofFn_multiset_sum]
  exact Fintype.sum_equiv e _ _ fun i => congrArg (fun x => ({x} : Multiset α)) (h i)

private theorem parameterOrbit_map (ζ : ℂˣ) {r : ℕ} (hζ : ζ ^ r = 1) (x : Parameter) :
    (parameterOrbit ζ r x).map (shift ζ) = parameterOrbit ζ r x := by
  cases r with
  | zero => simp [parameterOrbit]
  | succ k =>
    unfold parameterOrbit
    rw [Multiset.map_coe, List.map_ofFn]
    apply ofFn_multiset_eq_of_equiv _ _ (finRotate (k + 1))
    intro i
    change shift ζ (orbitTerm ζ x i.val) = orbitTerm ζ x (finRotate (k + 1) i).val
    rw [shift_orbitTerm]
    by_cases hi : i = Fin.last k
    · rw [hi, finRotate_last]
      simp [orbitTerm, hζ]
    · rw [coe_finRotate_of_ne_last hi]

private theorem parameterOrbit_nodup (ζ : ℂˣ) {r : ℕ} (hζ : orderOf ζ = r) (x : Parameter) :
    (parameterOrbit ζ r x).Nodup := by
  apply Multiset.coe_nodup.mpr
  apply List.nodup_ofFn.mpr
  intro i j h
  have hp := congrArg Prod.snd h
  change ζ ^ i.val * x.2 = ζ ^ j.val * x.2 at hp
  exact Fin.ext (pow_injOn_Iio_orderOf (hζ.symm ▸ i.isLt) (hζ.symm ▸ j.isLt)
    (mul_right_cancel hp))

private theorem exists_parameterOrbit_seeds (ζ : ℂˣ) {r : ℕ} (hr : 0 < r)
    (hζ : orderOf ζ = r) (M : Multiset Parameter) :
    M.map (shift ζ) = M → ∃ S : Multiset Parameter, M = S.bind (parameterOrbit ζ r) := by
  classical
  refine Multiset.strongInductionOn M ?_
  intro M ih hM
  by_cases h0 : M = 0
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h0
  let O := parameterOrbit ζ r x
  have hO : O.map (shift ζ) = O :=
    parameterOrbit_map ζ (hζ ▸ pow_orderOf_eq_one ζ) x
  have hreach (i : ℕ) : orbitTerm ζ x i ∈ M := by
    induction i with
    | zero => simpa [orbitTerm] using hx
    | succ i hi =>
      rw [← shift_orbitTerm, ← hM]
      exact Multiset.mem_map_of_mem (shift ζ) hi
  have hle : O ≤ M := (Multiset.le_iff_subset (parameterOrbit_nodup ζ hζ x)).mpr fun _ hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hy)
    exact hreach i.val
  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hle
  have hne : O ≠ 0 := by
    apply Multiset.card_pos.mp
    simpa [O, parameterOrbit] using hr
  have hpos : 0 < O := lt_of_le_of_ne zero_le hne.symm
  have hlt : R < M := hR ▸ lt_add_of_pos_left R hpos
  have hstable : R.map (shift ζ) = R := add_left_cancel (a := O) <| calc
    O + R.map (shift ζ) = M.map (shift ζ) := by rw [hR, Multiset.map_add, hO]
    _ = O + R := hM.trans hR
  obtain ⟨S, hS⟩ := ih R hlt hstable
  exact ⟨x ::ₘ S, by rw [hR, Multiset.cons_bind, ← hS]⟩

private theorem ofFn_orbits (ζ : ℂˣ) (r : ℕ) {s : ℕ} (b : Fin s → Parameter) :
    (↑(List.ofFn b) : Multiset Parameter).bind (parameterOrbit ζ r) =
      List.ofFn (fun j : Fin (s * r) =>
        orbitTerm ζ (b (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2.val) := by
  unfold parameterOrbit
  rw [Multiset.coe_bind, List.ofFn_mul, List.flatMap, List.map_ofFn]
  congr 3
  funext i
  apply congrArg List.ofFn
  funext j
  have hindex (h : i.val * r + j.val < s * r) :
      (⟨i.val * r + j.val, h⟩ : Fin (s * r)) = finProdFinEquiv (i, j) := by
    apply Fin.ext
    change i.val * r + j.val = j.val + r * i.val
    ac_rfl
  simp only [hindex, Equiv.symm_apply_apply]

/-- A stable finite family of ranks and unramified parameters is a disjoint
union of full parameter orbits, with each occurrence indexed individually. -/
def UnramifiedSteinbergParameterOrbitsStatement : Prop :=
  ∀ (ζ : ℂˣ) (r : ℕ), 0 < r → orderOf ζ = r →
    ∀ {k : ℕ} (a : Fin k → ℕ × ℂˣ) (e : Equiv.Perm (Fin k)),
      (∀ i, (a (e i)).1 = (a i).1 ∧ (a (e i)).2 = ζ * (a i).2) →
      ∃ (s : ℕ) (b : Fin s → ℕ × ℂˣ) (f : Fin k ≃ Fin s × Fin r),
        ∀ i, (a i).1 = (b (f i).1).1 ∧ (a i).2 = ζ ^ (f i).2.val * (b (f i).1).2

theorem unramifiedSteinbergParameterOrbits : UnramifiedSteinbergParameterOrbitsStatement := by
  intro ζ r hr hζ k a e he
  let M : Multiset Parameter := List.ofFn a
  have hM : M.map (shift ζ) = M := by
    change (↑(List.ofFn a) : Multiset Parameter).map (shift ζ) = ↑(List.ofFn a)
    rw [Multiset.map_coe, List.map_ofFn]
    exact ofFn_multiset_eq_of_equiv _ _ e fun i => Prod.ext (he i).1.symm (he i).2.symm
  obtain ⟨S, hS⟩ := exists_parameterOrbit_seeds ζ hr hζ M hM
  let L := S.toList
  have hL : (L : Multiset Parameter) = S := Multiset.coe_toList S
  rw [← hL, ← List.ofFn_get L, ofFn_orbits] at hS
  obtain ⟨f, hf⟩ := Combinatorics.exists_equiv_of_ofFn_multiset_eq a _ hS
  refine ⟨L.length, L.get, f.trans finProdFinEquiv.symm, fun i => ?_⟩
  have hn := congrArg Prod.fst (hf i)
  have hz := congrArg Prod.snd (hf i)
  exact ⟨hn, hz⟩

end Langlands.BaseChange
