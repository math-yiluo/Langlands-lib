import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Polynomial growth of a graded module

Finite generation over a commutative algebra bounds the dimension of
truncations of a grading with finite-dimensional homogeneous pieces. -/

open Function Set
open scoped BigOperators

namespace Langlands.Algebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Every truncation is finite-dimensional, with dimension bounded by
`C * (n + 1) ^ d` for a single constant `C` and all upper degrees `n`. -/
def HasPolynomialGradedGrowth (M : ℕ → Submodule k V) (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, FiniteDimensional k ↥(⨆ i : Fin (n + 1), M i) ∧
    Module.finrank k ↥(⨆ i : Fin (n + 1), M i) ≤ C * (n + 1) ^ d

variable {A : Type*} [CommRing A] [Algebra k A] [Module A V] [IsScalarTower k A V]

private def scalarAction (a : A) : V →ₗ[k] V where
  toFun v := a • v
  map_add' := smul_add a
  map_smul' c v := smul_algebra_smul_comm c a v

@[simp]
private theorem scalarAction_apply (a : A) (v : V) :
    scalarAction (k := k) a v = a • v := rfl

omit [Algebra k A] [IsScalarTower k A V] in
private theorem monomial_smul_mem {ι : Type*} [Fintype ι]
    (M : ℕ → Submodule k V) (a : ι → A) (d : ι → ℕ)
    (ha : ∀ i n v, v ∈ M n → a i • v ∈ M (d i + n))
    (p : ι → ℕ) {n : ℕ} {v : V} (hv : v ∈ M n) :
    (∏ i, a i ^ p i) • v ∈ M ((∑ i, d i * p i) + n) := by
  classical
  have hp (i : ι) (m l : ℕ) (u : V) (hu : u ∈ M l) :
      a i ^ m • u ∈ M (d i * m + l) := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [pow_succ', mul_smul]
      simpa only [Nat.mul_succ, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using
        ha i (d i * m + l) _ ih
  change (∏ i ∈ Finset.univ, a i ^ p i) • v ∈ M ((∑ i ∈ Finset.univ, d i * p i) + n)
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_smul, Nat.add_assoc]
    exact hp i (p i) _ _ ih

private theorem iSup_monomial_map_eq_top {ι J : Type*} [Fintype ι]
    (M : ℕ → Submodule k V) (A₀ : Subalgebra k A) (a : ι → A) (e : J → ℕ) (v : J → V)
    (hv : ∀ j, v j ∈ M (e j)) (hgen : Submodule.span A (range v) = ⊤)
    (hzero : ∀ r ∈ A₀, ∀ n x, x ∈ M n → r • x ∈ M n)
    (hA : Algebra.adjoin k (range a ∪ (A₀ : Set A)) = ⊤) :
    (⨆ (p : ι → ℕ) (j : J), (M (e j)).map (scalarAction (∏ i, a i ^ p i))) = ⊤ := by
  classical
  let W := ⨆ (p : ι → ℕ) (j : J), (M (e j)).map (scalarAction (∏ i, a i ^ p i))
  have hmap (p : ι → ℕ) (j : J) : (M (e j)).map (scalarAction (∏ i, a i ^ p i)) ≤ W :=
    le_iSup_of_le p (le_iSup (fun l ↦ (M (e l)).map (scalarAction (∏ i, a i ^ p i))) j)
  have hmem (p : ι → ℕ) (j : J) {x : V} (hx : x ∈ M (e j)) :
      (∏ i, a i ^ p i) • x ∈ W :=
    hmap p j (Submodule.mem_map_of_mem hx)
  have stable (r : A) (hr : r ∈ Algebra.adjoin k (range a ∪ (A₀ : Set A))) :
      ∀ x ∈ W, r • x ∈ W := by
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      change W ≤ W.comap (scalarAction r)
      refine iSup_le fun p ↦ iSup_le fun j ↦ ?_
      rintro _ ⟨x, hx, rfl⟩
      change r • (∏ i, a i ^ p i) • x ∈ W
      rcases hr with ⟨l, rfl⟩ | hr
      · let q := update p l (p l + 1)
        have hprod : ∏ i, a i ^ q i = a l * ∏ i, a i ^ p i := by
          rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (s := Finset.univ)
            (f := fun i ↦ a i ^ q i) (Finset.mem_univ l),
            Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (s := Finset.univ)
              (f := fun i ↦ a i ^ p i) (Finset.mem_univ l)]
          rw [show (∏ i ∈ Finset.univ \ {l}, a i ^ q i) =
              ∏ i ∈ Finset.univ \ {l}, a i ^ p i from Finset.prod_congr rfl fun i hi ↦ by
                rw [show q i = p i from update_of_ne (by simpa using hi) _ _]]
          simp only [q, update_self, pow_succ', mul_assoc]
        simpa only [hprod, mul_smul] using hmem q j hx
      · rw [smul_comm r]
        exact hmem p j (hzero r hr (e j) x hx)
    | algebraMap c =>
      intro x hx
      rw [algebraMap_smul]
      exact W.smul_mem c hx
    | add r s _ _ hr hs => exact fun x hx ↦ by simpa only [add_smul] using W.add_mem (hr x hx) (hs x hx)
    | mul r s _ _ hr hs => exact fun x hx ↦ by simpa only [mul_smul] using hr _ (hs x hx)
  let W' : Submodule A V :=
    { W.toAddSubmonoid with
      smul_mem' r x hx := stable r (by rw [hA]; trivial) x hx }
  have hW' : W' = ⊤ := top_unique (hgen ▸ Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    change v j ∈ W
    simpa using hmem (fun _ ↦ 0) j (hv j)))
  exact top_unique fun x _ ↦ show x ∈ W' from hW' ▸ trivial

private def truncate (M : ℕ → Submodule k V) [DirectSum.Decomposition M] (n : ℕ) : V →ₗ[k] V :=
  ∑ i ∈ Finset.range (n + 1),
    (M i).subtype ∘ₗ DFinsupp.lapply i ∘ₗ (DirectSum.decomposeLinearEquiv M).toLinearMap

private theorem truncate_of_mem (M : ℕ → Submodule k V) [DirectSum.Decomposition M]
    {n d : ℕ} {v : V} (hv : v ∈ M d) :
    truncate M n v = if d ≤ n then v else 0 := by
  rw [truncate, LinearMap.sum_apply]
  change (∑ i ∈ Finset.range (n + 1), (DirectSum.decompose M v i : V)) = _
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem d (Finset.mem_range_succ_iff.mpr h)
      (fun i _ hi ↦ DirectSum.decompose_of_mem_ne M hv hi.symm)]
    exact DirectSum.decompose_of_mem_same M hv
  · refine Finset.sum_eq_zero fun i hi ↦ DirectSum.decompose_of_mem_ne M hv ?_
    exact fun he ↦ h (he ▸ Finset.mem_range_succ_iff.mp hi)

/-- In a graded module with finite-dimensional homogeneous pieces, suppose
homogeneous vectors generate over an algebra generated by a degree-preserving
subalgebra and finitely many operators of positive degree. The dimensions of
the truncations are bounded by a polynomial whose exponent is the number of
positive-degree generators. -/
theorem finrank_iSup_le_polynomial_of_graded_generators
    {ι J : Type*} [Fintype ι] [Fintype J] (M : ℕ → Submodule k V)
    [DirectSum.Decomposition M] [∀ n, FiniteDimensional k (M n)]
    (A₀ : Subalgebra k A) (a : ι → A) (d : ι → ℕ) (e : J → ℕ) (v : J → V)
    (hd : ∀ i, 0 < d i) (hv : ∀ j, v j ∈ M (e j))
    (hgen : Submodule.span A (range v) = ⊤)
    (hzero : ∀ r ∈ A₀, ∀ n x, x ∈ M n → r • x ∈ M n)
    (ha : ∀ i n x, x ∈ M n → a i • x ∈ M (d i + n))
    (hA : Algebra.adjoin k (range a ∪ (A₀ : Set A)) = ⊤) :
    HasPolynomialGradedGrowth M (Fintype.card ι) := by
  classical
  let basis (j : J) := Module.finBasis k (M (e j))
  let β := Σ j : J, Fin (Module.finrank k (M (e j)))
  refine ⟨Fintype.card β, fun n ↦ ?_⟩
  let monomial (q : ι → Fin (n + 1)) (b : β) : V :=
    (∏ i, a i ^ (q i : ℕ)) • (basis b.1 b.2 : V)
  let B := Submodule.span k (range fun p : (ι → Fin (n + 1)) × β ↦ monomial p.1 p.2)
  have hle : (⨆ i : Fin (n + 1), M i) ≤ B := by
    refine iSup_le fun i x hx ↦ ?_
    have hproj : truncate M n x = x := by
      rw [truncate_of_mem M hx, ite_eq_left (Nat.le_of_lt_succ i.isLt)]
    rw [← hproj]
    suffices h : (⊤ : Submodule k V) ≤ B.comap (truncate M n) from h Submodule.mem_top
    rw [← iSup_monomial_map_eq_top M A₀ a e v hv hgen hzero hA]
    refine iSup_le fun p ↦ iSup_le fun j ↦ ?_
    rintro _ ⟨y, hy, rfl⟩
    change truncate M n ((∏ i, a i ^ p i) • y) ∈ B
    rw [truncate_of_mem M (monomial_smul_mem M a d ha p hy)]
    split_ifs with hdg
    · have hpn (i : ι) : p i ≤ n := calc
        p i ≤ d i * p i := Nat.le_mul_of_pos_left _ (hd i)
        _ ≤ ∑ j, d j * p j := Finset.single_le_sum (f := fun j ↦ d j * p j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ ≤ n := (Nat.le_add_right _ _).trans hdg
      let q (i : ι) : Fin (n + 1) := ⟨p i, Nat.lt_succ_of_le (hpn i)⟩
      have hyb : ∑ l, (basis j).repr ⟨y, hy⟩ l • (basis j l : V) = y := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg (fun z : M (e j) ↦ (z : V)) ((basis j).sum_repr ⟨y, hy⟩)
      rw [← hyb, Finset.smul_sum]
      refine B.sum_mem fun l _ ↦ ?_
      rw [smul_algebra_smul_comm]
      exact B.smul_mem _ (Submodule.subset_span ⟨(q, ⟨j, l⟩), rfl⟩)
    · exact B.zero_mem
  let : FiniteDimensional k B := .span_of_finite k (finite_range _)
  refine ⟨.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle), ?_⟩
  apply (Submodule.finrank_mono hle).trans
  simpa only [B, Set.finrank, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm] using
    (finrank_range_le_card (R := k) (fun p : (ι → Fin (n + 1)) × β ↦ monomial p.1 p.2))

end Langlands.Algebra
