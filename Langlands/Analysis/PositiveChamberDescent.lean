import Langlands.Analysis.WeightedRayDescent
import Mathlib.Topology.Algebra.Group.Compact

/-! # Descent in a positive chamber on a covering group -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set
open scoped Pointwise
namespace Langlands.Analysis

variable {I A E G : Type*} [CommGroup A] [Group E] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- A point of the positive chamber with arbitrary lift of its product with
a member of the right factor. -/
def chamberPoints (u : I → A → ℝ) (j : A →* G) (π : E →* G) (K : Set G) : Set (A × E) :=
  {x | (∀ i, 0 ≤ u i x.1) ∧ ∃ k ∈ K, π x.2 = j x.1 * k}

variable [Fintype I] (u : I → A → ℝ) (j : A →* G) (π : E →* G) (K : Set G)
  (r : I → A) (t : I → E) (s : A → ℝ) (f : E → ℂ) (g : I → E → ℂ)

omit [Fintype I] in
private theorem coordinate_pow (hu : ∀ i a b, u i (a * b) = u i a + u i b)
    (a : A) (l : I) (m : ℕ) : u l (a ^ m) = m * u l a := by
  induction m with
  | zero =>
    have h := hu l 1 1
    rw [one_mul] at h
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    linarith
  | succ m ih => rw [pow_succ,hu,ih,Nat.cast_succ,add_mul,one_mul]

private theorem exists_large_coordinate {v : I → ℝ} {B : ℝ}
    (h : (Fintype.card I : ℝ) * B + 1 ≤ ∑ i, v i) :
    ∃ i, B ≤ v i ∧ ∀ l, v l ≤ v i := by
  have hex : ∃ i, B ≤ v i := by
    by_contra! hu
    have h' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hu i).le)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h'
    linarith
  obtain ⟨i,hi⟩ := hex
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ v ⟨i,Finset.mem_univ _⟩
  exact ⟨l,hi.trans (hl i (Finset.mem_univ _)),fun k => hl k (Finset.mem_univ _)⟩

/-- Bounds for the error in a direction with largest coordinate suffice on
all right compact sets. Only finitely many shifts of a given compact are needed
for any fixed length of descent. -/
theorem hasRayDescent_chamberPoints (hK : IsCompact K)
    (hu : ∀ i a b, u i (a * b) = u i a + u i b)
    (hr : ∀ i, 1 ≤ u i (r i)) (hoff : ∀ i l, l ≠ i → u l (r i) = 0)
    (ht : ∀ i, π (t i) = j (r i)) (hs : ∀ a, 0 < s a)
    (hm : ∀ a b, s (a * b) = s a * s b)
    (he : ∀ W : Set G, IsCompact W → ∃ B : ℝ, 0 ≤ B ∧
      ∀ i (x : chamberPoints u j π W), (∀ l, u l x.val.1 ≤ u i x.val.1) →
        ‖f x.val.2 - g i x.val.2‖ ≤ B) :
    HasRayDescent (fun x : chamberPoints u j π K => x.val.2)
      (fun x => ∑ i, u i x.val.1) (fun x => s x.val.1) f t (fun i n => s (r i ^ n)) g := by
  classical
  intro n hn
  let d := fun p : I × Fin (n+1) => j (r p.1 ^ p.2.val)⁻¹
  let W := range d * K
  have hW : IsCompact W := (finite_range d).isCompact.mul hK
  obtain ⟨B,hB,hbound⟩ := he W hW
  obtain ⟨L,hL⟩ := (finite_range (fun i => (n : ℝ) * u i (r i))).bddAbove
  let M := max 0 L
  have hM : 0 ≤ M := le_max_left _ _
  let D := max (max M B) ((Fintype.card I : ℝ) * M + 1)
  have hMD : M ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hBD : B ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨D,hM.trans hMD,?_⟩
  rintro ⟨⟨a,y⟩,ha,k,hk,hky⟩ hx
  change D ≤ ∑ i, u i a at hx
  change π y = j a * k at hky
  change ∀ i, 0 ≤ u i a at ha
  obtain ⟨i,hi,hmax⟩ := exists_large_coordinate (v := fun l => u l a) (B := M)
    ((le_max_right _ _).trans hx)
  let a' := fun m : ℕ => (r i ^ m)⁻¹ * a
  let y' := fun m : ℕ => (t i ^ m)⁻¹ * y
  have hfac (m : ℕ) : r i ^ m * a' m = a := mul_inv_cancel_left _ _
  have hcoord (l : I) (m : ℕ) : u l a = m * u l (r i) + u l (a' m) := by
    rw [← coordinate_pow u hu,← hu,hfac]
  have hdrop (m : ℕ) : (∑ l, u l a) = m * u i (r i) + ∑ l, u l (a' m) := by
    rw [Finset.sum_congr rfl (fun l _ => hcoord l m),Finset.sum_add_distrib,
      Finset.sum_eq_single i]
    · intro l _ hli
      rw [hoff i l hli,mul_zero]
    · simp
  have hle (m : ℕ) (hmn : m ≤ n) : (m : ℝ) * u i (r i) ≤ M :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (zero_le_one.trans (hr i))).trans
      ((hL (mem_range_self i)).trans (le_max_right _ _))
  have hmem (m : ℕ) (hmn : m ≤ n) : (a' m, y' m) ∈ chamberPoints u j π K := by
    refine ⟨fun l => ?_,k,hk,?_⟩
    · change 0 ≤ u l (a' m)
      by_cases hli : l = i
      · subst l
        linarith [hle m hmn,hcoord i m]
      · have h := hcoord l m
        rw [hoff i l hli,mul_zero,zero_add] at h
        exact h ▸ ha l
    · change π (y' m) = j (a' m) * k
      simp only [a',y',map_mul,map_inv,map_pow,ht,hky,mul_assoc]
  have herr (m : ℕ) (hmn : m ≤ n) : ‖f (y' m) - g i (y' m)‖ ≤ D := by
    have hmem' : (a,y' m) ∈ chamberPoints u j π W := by
      refine ⟨ha, j (r i ^ m)⁻¹ * k, Set.mul_mem_mul ⟨(i,⟨m,by omega⟩),rfl⟩ hk,?_⟩
      change π (y' m) = j a * (j (r i ^ m)⁻¹ * k)
      unfold y'
      rw [map_mul,map_inv,map_pow,ht,hky,← map_pow,← map_inv,← mul_assoc,← map_mul,
        mul_comm _ a,map_mul,mul_assoc]
    exact (hbound i ⟨_,hmem'⟩ hmax).trans hBD
  have hsc (l : ℕ) (hl : l ≤ n) : s (a' (n-l)) = s (a' n) * s (r i ^ l) := by
    rw [← hm]
    apply congrArg s
    apply mul_left_cancel (a := r i ^ (n-l))
    rw [hfac,mul_left_comm,← pow_add,Nat.sub_add_cancel hl,mul_comm,hfac]
  refine ⟨i,y' n,s (a' n),hs _,(mul_inv_cancel_left (t i ^ n) y).symm,?_,?_,?_⟩
  · change s a = _
    rw [← hm,mul_comm,hfac]
  · simpa [y'] using herr 0 (Nat.zero_le _)
  · intro l hl
    let m := n-l
    refine ⟨⟨_,hmem m (Nat.sub_le _ _)⟩,?_,?_,?_,hsc l hl.le,herr m (Nat.sub_le _ _)⟩
    · change (∑ i, u i (a' m)) + 1 ≤ ∑ i, u i a
      rw [hdrop m,add_comm]
      exact add_le_add_left (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ m by omega))
        (hr i)) _
    · change (∑ i, u i a) ≤ (∑ i, u i (a' m)) + D
      rw [hdrop m,add_comm]
      exact add_le_add_right ((hle m (Nat.sub_le _ _)).trans hMD) _
    · change y' m = t i ^ l * y' n
      apply mul_left_cancel (a := t i ^ m)
      rw [← mul_assoc (t i ^ m) (t i ^ l),← pow_add,show m + l = n by omega]
      simp [y']

omit [Fintype I] in
/-- On an individual generating ray the distinguished coordinate is always
maximal, so the same error bound holds on translates of every compact set. -/
theorem chamberPoints_ray_error [TopologicalSpace E] (hp : Continuous π)
    (hu : ∀ i a b, u i (a * b) = u i a + u i b)
    (hr : ∀ i, 1 ≤ u i (r i)) (hoff : ∀ i l, l ≠ i → u l (r i) = 0)
    (ht : ∀ i, π (t i) = j (r i))
    (he : ∀ W : Set G, IsCompact W → ∃ B : ℝ, 0 ≤ B ∧
      ∀ i (x : chamberPoints u j π W), (∀ l, u l x.val.1 ≤ u i x.val.1) →
        ‖f x.val.2 - g i x.val.2‖ ≤ B) (i : I) (U : Set E) (hU : IsCompact U) :
    ∃ M : ℝ, ∀ n : ℕ, ∀ x ∈ U, ‖f (t i ^ n * x) - g i (t i ^ n * x)‖ ≤ M := by
  obtain ⟨B,_,hB⟩ := he (π '' U) (hU.image hp)
  refine ⟨B,fun n x hx => ?_⟩
  have hpos : 0 ≤ u i (r i ^ n) := by
    rw [coordinate_pow u hu]
    exact mul_nonneg (by positivity) (zero_le_one.trans (hr i))
  have ho (l : I) (hl : l ≠ i) : u l (r i ^ n) = 0 := by rw [coordinate_pow u hu,hoff i l hl,mul_zero]
  have hmem : (r i ^ n, t i ^ n * x) ∈ chamberPoints u j π (π '' U) := by
    refine ⟨fun l => ?_,π x,mem_image_of_mem π hx,?_⟩
    · by_cases hl : l = i
      · subst l
        exact hpos
      · exact (ho l hl).ge
    · simp only [map_mul,map_pow,ht]
  refine hB i ⟨_,hmem⟩ (fun l => ?_)
  by_cases hl : l = i
  · subst l
    exact le_rfl
  · exact (ho l hl).le.trans hpos

end Langlands.Analysis
