import Langlands.Endoscopy.Classical.SplitBCStatement

/-! # The standard isotropic flag and upper triangular factorization in split types B and C -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC

open GeneralLinear Module
open scoped _root_.Matrix
universe u

variable {b : Family} {n k : ℕ} {F : Type*} [Field F]

private theorem size_bounds (b : Family) (n : ℕ) :
    2 * n ≤ size b n ∧ size b n ≤ 2 * n + 1 := by
  cases b <;> simp [size]

private theorem rev_sum (i : Index b n) : i.val + i.rev.val + 1 = size b n := by
  rw [Fin.val_rev]
  omega

private theorem gram_nonzero (i : Index b n) : gram b n F i i.rev ≠ 0 := by
  simp only [gram, Matrix.of_apply, ite_true]
  split <;> simp

private theorem gram_apply (v : Index b n → F) (i : Index b n) :
    (gram b n F *ᵥ v) i = gram b n F i i.rev * v i.rev := by
  simp [Matrix.mulVec, dotProduct, gram, ite_mul]

private theorem unit_gram (b : Family) (n : ℕ) (F : Type*) [Field F] : IsUnit (gram b n F) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  funext i
  have he := congrFun h i.rev
  rw [gram_apply, gram_apply] at he
  simpa only [Fin.rev_rev] using mul_left_cancel₀ (gram_nonzero _) he

private theorem flag_dim (b : Family) (F : Type*) [Field F] (hk : k ≤ n) :
    finrank F (flag b n F k) = k := by
  have h : k ≤ size b n := by have := size_bounds b n; omega
  let j := Fin.castLE h
  have hj : Function.Injective j := fun _ _ e => Fin.ext (congrArg (@Fin.val (size b n)) e)
  have he : flag b n F k = Submodule.span F (Set.range fun i => Pi.single (j i) 1) := by
    unfold flag
    congr 1
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨j i, i.isLt, rfl⟩
  rw [he]
  exact (finrank_span_eq_card ((Pi.linearIndependent_single_one (Index b n) F).comp j hj)).trans
    (Fintype.card_fin k)

private theorem mem_flag {v : Index b n → F} :
    v ∈ flag b n F k ↔ ∀ i, k ≤ i.val → v i = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x h =>
      obtain ⟨j, hj, rfl⟩ := h
      intro i hi
      exact Pi.single_eq_of_ne (show i ≠ j from ne_of_gt (Fin.lt_def.mpr (hj.trans_le hi))) _
    | zero => simp
    | add x y _ _ hx hy => intro i hi; simp [hx i hi, hy i hi]
    | smul a x _ hx => intro i hi; simp [hx i hi]
  · intro hv
    have he : (∑ i, v i • Pi.single i (1 : F)) = v := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val < k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · simp [hv i (le_of_not_gt hi)]

private theorem isotropic (hk : k ≤ n) {v w : Index b n → F}
    (hv : v ∈ flag b n F k) (hw : w ∈ flag b n F k) : v ⬝ᵥ (gram b n F *ᵥ w) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : k ≤ i.val
  · rw [mem_flag.mp hv i hi, zero_mul]
  · have hr : k ≤ i.rev.val := by have := size_bounds b n; rw [Fin.val_rev]; omega
    rw [gram_apply, mem_flag.mp hw i.rev hr, mul_zero, mul_zero]

/-- The two inclusions are the actions of a unit and its inverse on the same space. -/
private theorem map_eq_iff (g : GeneralLinear (size b n) F) (k : ℕ) :
    (flag b n F k).map g.val.toLin' = flag b n F k ↔
    (flag b n F k).map g.val.toLin' ≤ flag b n F k ∧
    (flag b n F k).map (g⁻¹).val.toLin' ≤ flag b n F k := by
  rw [le_antisymm_iff]
  apply and_congr_right'
  constructor
  · intro h v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp (h hw)
    simpa only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, g.inv_mul, Matrix.one_mulVec] using hx
  · intro h v hv
    refine Submodule.mem_map.mpr ⟨_, h (Submodule.mem_map.mpr ⟨v, hv, rfl⟩), ?_⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, g.mul_inv,
      Matrix.one_mulVec]

private theorem map_le_iff (g : GeneralLinear (size b n) F) (k : ℕ) :
    (flag b n F k).map g.val.toLin' ≤ flag b n F k ↔
    ∀ i j : Index b n, k ≤ i.val → j.val < k → g.val i j = 0 := by
  rw [Submodule.map_le_iff_le_comap]
  unfold flag
  rw [Submodule.span_le]
  constructor
  · intro h i j hi hj
    have hv := Submodule.mem_comap.mp (h (show Pi.single j (1 : F) ∈
      {v | ∃ l : Index b n, l.val < k ∧ v = Pi.single l 1} from ⟨j, hj, rfl⟩))
    simpa only [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply] using
      mem_flag.mp hv i hi
  · rintro h _ ⟨j, hj, rfl⟩
    apply Submodule.mem_comap.mpr
    apply mem_flag.mpr
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    exact fun i hi => h i j hi hj

/-- The isometry equation pairs an entry of the matrix with its reflection
across the antidiagonal in the inverse matrix. -/
private theorem reflected (g : points b n F) (i j : Index b n) :
    g.val.val i j * gram b n F i i.rev =
      gram b n F j j.rev * (g.val⁻¹).val j.rev i.rev := by
  have he : g.val.valᵀ * gram b n F * g.val.val = gram b n F := g.property.1
  have hr : g.val.valᵀ * gram b n F = gram b n F * (g.val⁻¹).val := by
    conv_rhs => rw [← he, Matrix.mul_assoc _ g.val.val, g.val.mul_inv, Matrix.mul_one]
  have hc := congrArg (fun A : Mat b n F => A j i.rev) hr
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hc
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j.rev] at hc
  · exact hc
  · intro l hl
    simp [gram, hl]
  · intro l hl
    simp [gram, Ne.symm hl]

private theorem borel_iff (g : points b n F) :
    g ∈ borel b n F ↔ ∀ k ≤ n, (flag b n F k).map g.val.val.toLin' = flag b n F k := by
  simp only [map_eq_iff, map_le_iff]
  constructor
  · intro hg k _
    have hu : g.val.val.IsUpperTriangular := hg
    have hi : (g.val⁻¹).val.IsUpperTriangular := (upperTriangularSubgroup _ F).inv_mem hu
    exact ⟨fun _ _ hi' hj => hu (Fin.lt_def.mpr (hj.trans_le hi')),
      fun _ _ hi' hj => hi (Fin.lt_def.mpr (hj.trans_le hi'))⟩
  · intro h
    change ∀ i j : Index b n, j < i → g.val.val i j = 0
    intro i j hij
    by_cases hj : j.val < n
    · exact (h (j.val + 1) hj).1 i j hij (Nat.lt_succ_self _)
    · have hr : i.rev.val < n := by
        have hij' : j.val < i.val := hij
        have := size_bounds b n
        rw [Fin.val_rev]
        omega
      have hz := (h (i.rev.val + 1) hr).2 j.rev i.rev (Fin.rev_lt_rev.mpr hij)
        (Nat.lt_succ_self _)
      have he := reflected g i j
      rw [hz, mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (gram_nonzero _)

private theorem diag_mul_inverse {g : points b n F} (hg : g ∈ borel b n F) (i : Index b n) :
    g.val.val i i * (g.val⁻¹).val i i = 1 := by
  have hu : g.val.val.IsUpperTriangular := hg
  have hi : (g.val⁻¹).val.IsUpperTriangular := (upperTriangularSubgroup _ F).inv_mem hu
  have he := congrArg (fun A : Mat b n F => A i i) g.val.mul_inv
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_eq_single i] at he
  · exact he
  · intro j hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hu h, zero_mul]
    · rw [hi h, mul_zero]

private theorem paired_diag {g : points b n F} (hg : g ∈ borel b n F) (i : Index b n) :
    g.val.val i i * g.val.val i.rev i.rev = 1 := by
  have he := reflected g i.rev i.rev
  rw [mul_comm (g.val.val _ _), Fin.rev_rev] at he
  rw [mul_left_cancel₀ (show gram b n F i.rev i ≠ 0 by simpa using
    (gram_nonzero (F := F) i.rev)) he]
  exact diag_mul_inverse hg i

private theorem odd_det (g : points .oddSO n F) : g.val.val.det = 1 := by
  have h : g.val ∈ (if Family.oddSO = .oddSO then determinant.ker else
      (⊤ : Subgroup (GeneralLinear (size .oddSO n) F))) := g.property.2
  rw [ite_eq_left rfl] at h
  exact congrArg Units.val (show determinant g.val = 1 from h)

private theorem middle_diag {g : points b n F} (hg : g ∈ borel b n F) (i : Index b n)
    (hi : n ≤ i.val) (hr : n ≤ i.rev.val) : g.val.val i i = 1 := by
  have hs := rev_sum i
  have hodd : size b n = 2 * n + 1 := by have := size_bounds b n; omega
  have hb : b = .oddSO := by
    cases b <;> simp only [size] at hodd <;> first | rfl | omega
  subst b
  have hfix : i.rev = i := Fin.ext (by omega)
  have hu : g.val.val.IsUpperTriangular := hg
  have hd := odd_det g
  rw [Matrix.det_of_isUpperTriangular hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hd
  have hp : ∏ j ∈ Finset.univ.erase i, g.val.val j j = 1 := by
    refine Finset.prod_involution (fun j _ => j.rev) (fun j _ => paired_diag hg j) ?_ ?_
      (fun j _ => Fin.rev_rev j)
    · intro j hj _ he
      apply (Finset.mem_erase.mp hj).1
      have hj' := rev_sum j
      rw [he] at hj'
      exact Fin.ext (by omega)
    · intro j hj
      have hne := (Finset.mem_erase.mp hj).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rw [Fin.rev_ne_iff, hfix]
      exact hne
  rwa [hp, mul_one] at hd

private theorem exists_diagonal {g : points b n F} (hg : g ∈ borel b n F) :
    ∃ t : Fin n → Fˣ, (diagonal b t).val = Matrix.diagonal (fun j => g.val.val j j) := by
  let t : Fin n → Fˣ := fun i =>
    ⟨g.val.val (row b i) (row b i), g.val.val (row b i).rev (row b i).rev,
      paired_diag hg _, (mul_comm _ _).trans (paired_diag hg _)⟩
  refine ⟨t, ?_⟩
  change Matrix.diagonal (fun j => (weight b j t).val) = _
  congr 1
  funext j
  unfold weight
  split
  · rfl
  · split
    · change g.val.val j.rev.rev j.rev.rev = _
      rw [Fin.rev_rev]
    · exact (middle_diag hg j (by omega) (by omega)).symm

private theorem diagonal_point {g : points b n F} (hg : g ∈ borel b n F)
    {D : GeneralLinear (size b n) F} (hD : D.val = Matrix.diagonal (fun i => g.val.val i i)) :
    D ∈ points b n F := by
  constructor
  · change D.valᵀ * gram b n F * D.val = gram b n F
    rw [hD, Matrix.diagonal_transpose]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hj : j = i.rev
    · subst j
      rw [mul_right_comm, paired_diag hg, one_mul]
    · simp [gram, hj]
  · have hu : g.val.val.IsUpperTriangular := hg
    have he : determinant D = determinant g.val := by
      apply Units.ext
      change D.val.det = g.val.val.det
      rw [hD, Matrix.det_diagonal, Matrix.det_of_isUpperTriangular hu]
    split
    · change determinant D = 1
      rw [he]
      subst b
      exact Units.ext (odd_det g)
    · exact Subgroup.mem_top _

private theorem torus_le_borel (b : Family) (n : ℕ) (F : Type*) [Field F] :
    torus b n F ≤ borel b n F := by
  intro t ht
  obtain ⟨s, hs⟩ : ∃ s : Fin n → Fˣ, diagonal b s = t.val := ht
  change t.val.val.IsUpperTriangular
  rw [← hs]
  change (Matrix.diagonal (fun i => (weight b i s).val)).IsUpperTriangular
  intro i j hij
  exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)

private theorem factor_iff (g : points b n F) :
    g ∈ borel b n F ↔ ∃ t : torus b n F, ∃ a : unipotent b n F, g = t.val * a.val := by
  constructor
  · intro hg
    obtain ⟨s, hs⟩ := exists_diagonal hg
    let t : points b n F := ⟨diagonal b s, diagonal_point hg hs⟩
    have ht : t ∈ torus b n F := ⟨s, rfl⟩
    have ha : t⁻¹ * g ∈ borel b n F :=
      mul_mem (inv_mem (torus_le_borel b n F ht)) hg
    refine ⟨⟨t, ht⟩, ⟨t⁻¹ * g, ha, ?_⟩, (mul_inv_cancel_left t g).symm⟩
    intro i
    have hne : g.val.val i i ≠ 0 := left_ne_zero_of_mul_eq_one (paired_diag hg i)
    have he : t.val.val * (t⁻¹ * g).val.val = g.val.val :=
      congrArg (fun x : points b n F => x.val.val) (mul_inv_cancel_left t g)
    have htv : t.val.val = Matrix.diagonal (fun j => g.val.val j j) := hs
    rw [htv] at he
    have hd := congrArg (fun A : Mat b n F => A i i) he
    rw [Matrix.diagonal_mul] at hd
    exact mul_left_cancel₀ hne (hd.trans (mul_one _).symm)
  · rintro ⟨t, a, rfl⟩
    exact mul_mem (torus_le_borel b n F t.property) a.property.1

/-- The standard isotropic flag and the two descriptions of its stabilizer. -/
theorem flagStatement : FlagStatement.{u} := by
  intro F _ _ b n
  exact ⟨unit_gram b n F,
    fun _ hk => ⟨flag_dim b F hk, fun _ hv _ hw => isotropic hk hv hw⟩,
    borel_iff, factor_iff⟩

end Langlands.Endoscopy.SplitBC
