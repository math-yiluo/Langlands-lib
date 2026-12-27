import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Idempotent

/-! Multiplication by matrix traces in a family of bounded dimension. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Function

namespace Langlands.Stabilization.Ordinary.Spectral.MatrixInsertion

section
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
    (a : V [⋀^ι]→ₗ[ℂ] ℂ) (T : V →ₗ[ℂ] V)

private def slots : MultilinearMap ℂ (fun _ : ι => V) ℂ :=
  ∑ i : ι, a.toMultilinearMap.compLinearMap
    (fun j => if j = i then T else LinearMap.id)

private theorem slots_apply (x : ι → V) :
    slots a T x = ∑ i, a (update x i (T (x i))) := by
  rw [slots, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MultilinearMap.compLinearMap_apply]
  apply a.congr_arg
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

/-- Apply the endomorphism in one argument at a time and sum over all arguments. -/
def insert : V [⋀^ι]→ₗ[ℂ] ℂ where
  toMultilinearMap := slots a T
  map_eq_zero_of_eq' := by
    intro x i j he hn
    change slots a T x = 0
    rw [slots_apply]
    have hz (k : ι) (_ : k ∈ Finset.univ) (hk : k ∉ ({i,j} : Finset ι)) :
        a (update x k (T (x k))) = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact a.map_eq_zero_of_eq _ (by
        rw [update_of_ne (Ne.symm hk.1), update_of_ne (Ne.symm hk.2), he]) hn
    rw [← Finset.sum_subset (Finset.subset_univ {i,j}) hz, Finset.sum_pair hn]
    have hs : (update x j (T (x j))) ∘ Equiv.swap i j = update x i (T (x i)) := by
      funext k
      by_cases hi : k = i
      · subst k
        simp [he]
      by_cases hj : k = j
      · subst k
        simp [hn, hi, he]
      simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
    rw [← hs]
    exact a.map_swap_add _ hn

theorem insert_apply (x : ι → V) : insert a T x = ∑ i, a (update x i (T (x i))) :=
  slots_apply a T x

end

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Index (N : ℕ) := Fin (N * N)

variable {n N : ℕ}

private theorem expand_column (B : Mat n) (i j : Fin n) :
    B * Matrix.single i j 1 = ∑ k, B k i • Matrix.single k j 1 := by
  ext r s
  by_cases h : s = j
  · subst s
    rw [Matrix.mul_single_apply_same, mul_one, Matrix.sum_apply, Finset.sum_eq_single r]
    · simp
    · intro k _ hk
      simp [Matrix.single, hk]
    · simp
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, Matrix.sum_apply]
    exact (Finset.sum_eq_zero fun k _ => by simp [Matrix.single, Ne.symm h]).symm

private theorem basis_slot (a : Mat n [⋀^Index N]→ₗ[ℂ] ℂ) (B : Mat n)
    (e : Index N ≃ Fin n × Fin n) (i : Index N) :
    let x := fun j => Matrix.stdBasis ℂ (Fin n) (Fin n) (e j)
    a (update x i (B * x i)) = B (e i).1 (e i).1 * a x := by
  intro x
  have hx (j) : x j = Matrix.single (e j).1 (e j).2 1 :=
    Matrix.stdBasis_eq_single _ _ _
  rw [hx i, expand_column, a.map_update_sum, Finset.sum_eq_single (e i).1]
  · rw [a.map_update_smul, ← hx i, update_eq_self, smul_eq_mul]
  · intro k _ hk
    obtain ⟨j,hj⟩ := e.surjective (k, (e i).2)
    have hn : i ≠ j := fun hij => hk (by rw [hij, hj])
    have he : Matrix.single k (e i).2 (1 : ℂ) = x j := by rw [hx j, hj]
    rw [a.map_update_smul, he, a.map_update_self _ hn, smul_zero]
  · simp

/-- A single insertion formula works for every matrix size at most `N`.
An alternating form with `N²` arguments vanishes at smaller sizes. -/
theorem trace_mul (h : n ≤ N) (a : Mat n [⋀^Index N]→ₗ[ℂ] ℂ) (B : Mat n)
    (x : Index N → Mat n) :
    (∑ i, a (update x i (B * x i))) = (N : ℂ) * B.trace * a x := by
  have he : insert a (LinearMap.mulLeft ℂ B) = ((N : ℂ) * B.trace) • a := by
    apply (Matrix.stdBasis ℂ (Fin n) (Fin n)).ext_alternating
    intro v hv
    have hc := Fintype.card_le_of_injective v hv
    simp only [Index, Fintype.card_prod, Fintype.card_fin] at hc
    have hn : n = N := by nlinarith
    subst n
    let e : Index N ≃ Fin N × Fin N := Equiv.ofBijective v
      ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hv, by simp [Index]⟩)
    rw [insert_apply, smul_apply, smul_eq_mul]
    let y := fun j => Matrix.stdBasis ℂ (Fin N) (Fin N) (e j)
    calc
      _ = ∑ i, B (e i).1 (e i).1 * a y :=
        Finset.sum_congr rfl fun i _ => basis_slot a B e i
      _ = (∑ p : Fin N × Fin N, B p.1 p.1) * a y := by
        rw [← Finset.sum_mul, e.sum_comp (fun p => B p.1 p.1)]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, Matrix.trace]
        rfl
  exact (insert_apply a (LinearMap.mulLeft ℂ B) x).symm.trans
    (congrArg (fun f : Mat n [⋀^Index N]→ₗ[ℂ] ℂ => f x) he)

/-- Trace of an ordered product of `lᵢ xᵢ rᵢ`. -/
def word (l r : Index N → Mat n) : MultilinearMap ℂ (fun _ : Index N => Mat n) ℂ :=
  (Matrix.traceLinearMap (Fin n) ℂ ℂ).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ (N * N) (Mat n)).compLinearMap fun i =>
      (LinearMap.mulRight ℂ (r i)).comp (LinearMap.mulLeft ℂ (l i)))

/-- Alternation in the middle arguments only. -/
def alternating (l r : Index N → Mat n) : Mat n [⋀^Index N]→ₗ[ℂ] ℂ :=
  MultilinearMap.alternatization (word l r)

theorem alternating_apply (l x r : Index N → Mat n) :
    alternating l r x = ∑ σ : Equiv.Perm (Index N), Equiv.Perm.sign σ •
      Matrix.trace (List.ofFn (fun i => l i * x (σ i) * r i)).prod := by
  rw [alternating, MultilinearMap.alternatization_apply]
  rfl

theorem vanishes (h : n < N) (a : Mat n [⋀^Index N]→ₗ[ℂ] ℂ) : a = 0 := by
  apply (Matrix.stdBasis ℂ (Fin n) (Fin n)).ext_alternating
  intro v hv
  have hc := Fintype.card_le_of_injective v hv
  simp only [Index, Fintype.card_prod, Fintype.card_fin] at hc
  exfalso
  nlinarith

/-- The alternating expression is nonzero in the top matrix size.
The two outside units in each slot select a single matrix entry. -/
theorem detects (h : 0 < N) :
    ∃ l x r : Index N → Mat N, alternating l r x = 1 := by
  let e : Index N ≃ Fin N × Fin N := finProdFinEquiv.symm
  let b : Fin N := ⟨0,h⟩
  let l (i : Index N) : Mat N := Matrix.single b (e i).1 1
  let r (i : Index N) : Mat N := Matrix.single (e i).2 b 1
  let x (i : Index N) : Mat N := Matrix.single (e i).1 (e i).2 1
  let P : Mat N := Matrix.single b b 1
  have he (i) : l i * x i * r i = P := by simp [l, x, r, P]
  have hz (i j) (hij : i ≠ j) : l i * x j * r i = 0 := by
    by_cases ha : (e i).1 = (e j).1
    · have hb : (e j).2 ≠ (e i).2 := fun hb => hij (e.injective (Prod.ext ha hb.symm))
      unfold l x r
      rw [ha, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hb]
    · unfold l x
      rw [Matrix.single_mul_single_of_ne _ _ _ _ ha, zero_mul]
  refine ⟨l, x, r, ?_⟩
  rw [alternating, MultilinearMap.alternatization_apply, Finset.sum_eq_single 1]
  · rw [map_one, one_smul]
    change Matrix.trace (MultilinearMap.mkPiAlgebraFin ℂ (N*N) (Mat N)
      (fun i => l i * x i * r i)) = 1
    simp_rw [he]
    rw [MultilinearMap.mkPiAlgebraFin_apply_const]
    have hi : IsIdempotentElem P := by simp [IsIdempotentElem, P]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos h h).ne'
    rw [hk, hi.pow_succ_eq]
    exact Matrix.trace_single_eq_same _ _
  · intro σ _ hn
    have hσ : ∃ i, i ≠ σ i := by
      by_contra! hf
      exact hn (Equiv.ext fun i => (hf i).symm)
    obtain ⟨i,hi⟩ := hσ
    change Equiv.Perm.sign σ • Matrix.trace (MultilinearMap.mkPiAlgebraFin ℂ (N*N) (Mat N)
      (fun j => l j * x (σ j) * r j)) = 0
    rw [MultilinearMap.map_coord_zero _ i (hz i _ hi), Matrix.trace_zero, smul_zero]
  · simp

end Langlands.Stabilization.Ordinary.Spectral.MatrixInsertion
