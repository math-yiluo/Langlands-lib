import Langlands.Representation.Archimedean.GLMatrixUnitFamily
import Langlands.Representation.Archimedean.WeightMajorizationSquare
import Langlands.Representation.Archimedean.SpecialUnitaryRegularHarmonicStatement

/-!
# Integer weights of `𝔤𝔩_n` families

For a family satisfying the `𝔤𝔩_n` relations, the lowering closure of a subspace of
`wt e l` lies in the span of weight spaces dominated by `l` (`lowerSpan_le_wtDom`).
In finite dimension, the set of integer weights with nonzero weight spaces is invariant
under coordinate permutations by the `𝔰𝔩_2` string argument
(`IsGLFamily.exists_mem_wt_comp_perm`). For a finite-dimensional unitary `𝔤𝔩_n` family spanned
by the integer weight spaces dominated by `l`, every such weight is majorized by `l`
(`isMajorizedBy_of_mem_wt`). The quantity `blockValue A μ` is the scalar by which the sum
of the block Casimir and the cross trace acts on a block highest weight vector of weight `μ`.
The structure `IsRegularWeightFamily f l` collects the hypotheses on `f` and `l` used in the
harmonic-form argument.
-/

set_option autoImplicit false

namespace Langlands.Archimedean

open Finset

/-! ## Dominance -/

section Dominance

variable {n : ℕ}

/-- `ν` is dominated by `l`: every initial-segment sum of `ν` is at most that of `l`, and the
total sums agree. -/
def IsDominatedBy (l ν : Fin n → ℤ) : Prop :=
  (∀ m : ℕ, ∑ k ∈ univ.filter (fun k : Fin n => (k : ℕ) < m), ν k ≤
      ∑ k ∈ univ.filter (fun k : Fin n => (k : ℕ) < m), l k) ∧
    ∑ k, ν k = ∑ k, l k

theorem isDominatedBy_refl (l : Fin n → ℤ) : IsDominatedBy l l := ⟨fun _ => le_rfl, rfl⟩

theorem rootVec_apply (i j k : Fin n) :
    rootVec i j k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  simp [rootVec, Pi.single_apply]

theorem sum_filter_rootVec (i j : Fin n) (m : ℕ) :
    ∑ k ∈ univ.filter (fun k : Fin n => (k : ℕ) < m), rootVec i j k =
      (if (i : ℕ) < m then 1 else 0) - (if (j : ℕ) < m then 1 else 0) := by
  simp only [rootVec_apply, sum_sub_distrib, sum_ite_eq', mem_filter, mem_univ, true_and]

theorem sum_rootVec (i j : Fin n) : ∑ k, rootVec i j k = 0 := by
  simp only [rootVec_apply, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sub_self]

theorem IsDominatedBy.add_rootVec {l ν : Fin n → ℤ} (h : IsDominatedBy l ν) {i j : Fin n}
    (hij : j < i) : IsDominatedBy l (ν + rootVec i j) := by
  have hij' : (j : ℕ) < i := hij
  refine ⟨fun m => ?_, ?_⟩
  · simp only [Pi.add_apply, sum_add_distrib, sum_filter_rootVec]
    have := h.1 m
    split_ifs <;> omega
  · simp only [Pi.add_apply, sum_add_distrib, sum_rootVec, add_zero, h.2]

end Dominance

/-! ## Weights below a dominant weight -/

section WeightTheory

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {e : Fin n → Fin n → Module.End ℂ V}

/-- The span of the weight spaces of the weights dominated by `l`. -/
def wtDom (e : Fin n → Fin n → Module.End ℂ V) (l : Fin n → ℤ) : Submodule ℂ V :=
  ⨆ (ν : Fin n → ℤ) (_ : IsDominatedBy l ν), wt e ν

theorem wt_le_wtDom (l : Fin n → ℤ) : wt e l ≤ wtDom e l :=
  le_iSup₂_of_le l (isDominatedBy_refl l) le_rfl

namespace IsGLFamily

variable (he : IsGLFamily e)
include he

theorem apply_mem_wtDom {l : Fin n → ℤ} {x : V} (hx : x ∈ wtDom e l) {i j : Fin n}
    (hij : j < i) : e i j x ∈ wtDom e l := by
  refine (show wtDom e l ≤ (wtDom e l).comap (e i j) from iSup₂_le fun ν hν => ?_) hx
  rw [← Submodule.map_le_iff_le_comap]
  exact (he.map_wt_le ν i j).trans (le_iSup₂_of_le (ν + rootVec i j) (hν.add_rootVec hij) le_rfl)

/-- The lowering closure of weight vectors of weight `l` has weights dominated by `l`. -/
theorem lowerSpan_le_wtDom {A : Finset (Fin n)} {W : Submodule ℂ V} {l : Fin n → ℤ}
    (hW : W ≤ wt e l) : lowerSpan A e W ≤ wtDom e l :=
  lowerSpan_le (hW.trans (wt_le_wtDom l)) fun _ _ _ hij _ hx => he.apply_mem_wtDom hx hij

theorem pow_apply_mem_wt {ν : Fin n → ℤ} {x : V} (hx : x ∈ wt e ν) (i j : Fin n) (m : ℕ) :
    (e i j ^ m) x ∈ wt e (ν + (m : ℤ) • rootVec i j) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := he.apply_mem_wt ih i j
    have hw : ν + ((m + 1 : ℕ) : ℤ) • rootVec i j = ν + (m : ℤ) • rootVec i j + rootVec i j := by
      push_cast
      rw [add_smul, one_smul, add_assoc]
    rw [hw]
    exact h

/-- In a finite-dimensional space, the string of a weight vector under `e_{kl}`, `k ≠ l`, is
finite. -/
theorem exists_pow_ne_zero_and_pow_succ_eq_zero [FiniteDimensional ℂ V] {ν : Fin n → ℤ} {x : V}
    (hx : x ∈ wt e ν) (hx0 : x ≠ 0) {k l : Fin n} (hkl : k ≠ l) :
    ∃ t : ℕ, (e k l ^ t) x ≠ 0 ∧ (e k l ^ (t + 1)) x = 0 := by
  by_contra h
  push Not at h
  have hall : ∀ t : ℕ, (e k l ^ t) x ≠ 0 := by
    intro t
    induction t with
    | zero => simpa using hx0
    | succ t ih => exact h t ih
  have hli : LinearIndependent ℂ (fun t : ℕ => (e k l ^ t) x) := by
    refine Module.End.eigenvectors_linearIndependent' (e k k) (fun t : ℕ => (ν k : ℂ) + t) ?_ _
      fun t => ⟨?_, hall t⟩
    · intro a b hab
      simpa using hab
    · rw [Module.End.mem_eigenspace_iff, he.pow_apply_mem_wt hx k l t k]
      congr 1
      simp [rootVec_apply, hkl]
  have := hli.finite
  exact not_finite ℕ

/-- The `𝔰𝔩_2` relation `e_{kl} e_{lk}^{m+1} x = (m + 1)(s - m) e_{lk}^m x` for a vector `x` of
weight `ν` killed by `e_{kl}`, `s = ν_k - ν_l`. -/
theorem apply_pow_succ_apply {ν : Fin n → ℤ} {x : V} (hx : x ∈ wt e ν) {k l : Fin n}
    (hkl : k ≠ l) (h0 : e k l x = 0) (m : ℕ) :
    e k l ((e l k ^ (m + 1)) x) = (((m : ℂ) + 1) * (((ν k - ν l : ℤ) : ℂ) - m)) •
      (e l k ^ m) x := by
  induction m with
  | zero =>
    rw [pow_one, pow_zero, Module.End.one_apply, he.apply_apply k l l k, h0, map_zero, zero_add]
    simp only [ite_true, hx k, hx l, ← sub_smul]
    congr 1
    push_cast
    ring
  | succ m ih =>
    have hy := he.pow_apply_mem_wt hx l k (m + 1)
    rw [pow_succ' (e l k) (m + 1), Module.End.mul_apply, he.apply_apply k l l k, ih, map_smul,
      ← Module.End.mul_apply, ← pow_succ']
    simp only [ite_true, hy k, hy l]
    rw [← add_sub_assoc, ← add_smul, ← sub_smul]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, rootVec_apply, hkl, Ne.symm hkl,
      ite_true, smul_eq_mul]
    push_cast
    ring

theorem pow_apply_ne_zero {ν : Fin n → ℤ} {x : V} (hx : x ∈ wt e ν) (hx0 : x ≠ 0)
    {k l : Fin n} (hkl : k ≠ l) (h0 : e k l x = 0) :
    ∀ m : ℕ, (m : ℤ) ≤ ν k - ν l → (e l k ^ m) x ≠ 0 := by
  intro m
  induction m with
  | zero => intro _; simpa using hx0
  | succ m ih =>
    intro hm hzero
    have h := he.apply_pow_succ_apply hx hkl h0 m
    rw [hzero, map_zero] at h
    have hc : ((m : ℂ) + 1) * (((ν k - ν l : ℤ) : ℂ) - m) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) ?_
      rw [sub_ne_zero]
      intro h'
      have h'' : ν k - ν l = (m : ℤ) := by exact_mod_cast h'
      push_cast at hm
      omega
    exact ih (by push_cast at hm; omega) ((smul_eq_zero.mp h.symm).resolve_left hc)

/-- **Weyl group invariance** for a transposition. -/
theorem exists_mem_wt_comp_swap [FiniteDimensional ℂ V] {ν : Fin n → ℤ} {x : V}
    (hx : x ∈ wt e ν) (hx0 : x ≠ 0) (k l : Fin n) :
    ∃ y ∈ wt e (ν ∘ Equiv.swap k l), y ≠ 0 := by
  suffices H : ∀ k l : Fin n, k ≠ l → ν l ≤ ν k → ∃ y ∈ wt e (ν ∘ Equiv.swap k l), y ≠ 0 by
    by_cases hkl : k = l
    · subst hkl
      exact ⟨x, by simpa using hx, hx0⟩
    rcases le_total (ν l) (ν k) with h | h
    · exact H k l hkl h
    · rw [Equiv.swap_comm]
      exact H l k (Ne.symm hkl) h
  intro k l hkl hle
  obtain ⟨t, ht, ht'⟩ := he.exists_pow_ne_zero_and_pow_succ_eq_zero hx hx0 hkl
  have hx' : (e k l ^ t) x ∈ wt e (ν + (t : ℤ) • rootVec k l) := he.pow_apply_mem_wt hx k l t
  have h0 : e k l ((e k l ^ t) x) = 0 := by
    rw [← ht', pow_succ', Module.End.mul_apply]
  have hval : ∀ i, (ν + (t : ℤ) • rootVec k l) i =
      ν i + t * ((if i = k then 1 else 0) - (if i = l then 1 else 0)) := by
    intro i
    simp [rootVec_apply]
  refine ⟨(e l k ^ ((ν k - ν l).toNat + t)) ((e k l ^ t) x), ?_,
    he.pow_apply_ne_zero hx' ht hkl h0 _ ?_⟩
  · have h := he.pow_apply_mem_wt hx' l k ((ν k - ν l).toNat + t)
    convert h using 2
    funext i
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, rootVec_apply, smul_eq_mul,
      Equiv.swap_apply_def]
    have hs : (((ν k - ν l).toNat : ℕ) : ℤ) = ν k - ν l := Int.toNat_of_nonneg (by omega)
    by_cases hik : i = k
    · subst hik
      simp only [hkl, ite_true]
      push_cast
      omega
    · by_cases hil : i = l
      · subst hil
        simp only [hik, ite_true]
        push_cast
        omega
      · simp only [hik, hil, ↓reduceIte, sub_self, mul_zero, add_zero]
  · rw [hval k, hval l]
    simp only [ite_true, hkl, Ne.symm hkl]
    have hs : (((ν k - ν l).toNat : ℕ) : ℤ) = ν k - ν l := Int.toNat_of_nonneg (by omega)
    push_cast
    omega

/-- **Weyl group invariance** of the set of weights. -/
theorem exists_mem_wt_comp_perm [FiniteDimensional ℂ V] (π : Equiv.Perm (Fin n)) :
    ∀ {ν : Fin n → ℤ} {x : V}, x ∈ wt e ν → x ≠ 0 → ∃ y ∈ wt e (ν ∘ π), y ≠ 0 := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    intro ν x hx hx0
    exact ⟨x, by simpa using hx, hx0⟩
  | swap_mul f k l _ ih =>
    intro ν x hx hx0
    obtain ⟨y, hy, hy0⟩ := he.exists_mem_wt_comp_swap hx hx0 k l
    obtain ⟨z, hz, hz0⟩ := ih hy hy0
    exact ⟨z, by simpa [Equiv.Perm.coe_mul, Function.comp_assoc] using hz, hz0⟩

end IsGLFamily

/-- A permutation of `Fin n` mapping the initial segment of length `#S` onto `S`. -/
theorem exists_perm_initial_segment {n : ℕ} (S : Finset (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), ∀ (j : Fin n) (h : (j : ℕ) < #S),
      π j = (S.equivFin.symm ⟨j, h⟩ : Fin n) := by
  classical
  let f : Fin n → Fin n := fun j => if h : (j : ℕ) < #S then (S.equivFin.symm ⟨j, h⟩ : Fin n) else j
  have hinj : Set.InjOn f (univ.filter (fun j : Fin n => (j : ℕ) < #S) : Finset (Fin n)) := by
    intro a ha b hb hab
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    simp only [f, ha, hb, ↓reduceDIte] at hab
    have := S.equivFin.symm.injective (Subtype.ext hab)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin n)))
    (by simp) (subset_univ _) hinj
  refine ⟨g.trans (Equiv.subtypeUnivEquiv mem_univ), fun j h => ?_⟩
  have := hg j (by simp [h])
  simp only [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, this, f, h, ↓reduceDIte]

theorem sum_perm_initial_segment {n : ℕ} (S : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπ : ∀ (j : Fin n) (h : (j : ℕ) < #S), π j = (S.equivFin.symm ⟨j, h⟩ : Fin n))
    (ν : Fin n → ℤ) :
    ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < #S), ν (π j) = ∑ i ∈ S, ν i := by
  refine sum_bij (fun j _ => π j) (fun j hj => ?_) (fun a _ b _ hab => π.injective hab)
    (fun i hi => ?_) (fun _ _ => rfl)
  · simp only [mem_filter, mem_univ, true_and] at hj
    rw [hπ j hj]
    exact (S.equivFin.symm _).2
  · have hk := (S.equivFin ⟨i, hi⟩).2
    have hn : #S ≤ n := card_le_univ S |>.trans (by simp)
    refine ⟨⟨S.equivFin ⟨i, hi⟩, by omega⟩, by simp [hk], ?_⟩
    rw [hπ _ hk]
    simp

/-! ## The block Casimir value -/

/-- `∑ μ_i² + ∑_{i ≺_A j} (μ_i - μ_j)` for the block order `≺_A` of `BlockPrec A`. For
`A = univ` it is the eigenvalue of the Casimir `∑_{i,j} e_{ij} e_{ji}` on a highest weight
vector of weight `μ`. -/
def blockValue (A : Finset (Fin n)) (μ : Fin n → ℤ) : ℤ :=
  ∑ i, μ i ^ 2 + ∑ i, ∑ j, if BlockPrec A i j then μ i - μ j else 0

theorem IsGLFamily.blockCasimir_univ_apply_of_mem_hwSpace (he : IsGLFamily e) {l : Fin n → ℤ}
    {v : V} (hv : v ∈ hwSpace univ e l) :
    blockCasimir univ e v = (blockValue univ l : ℂ) • v := by
  rw [mem_hwSpace] at hv
  rw [he.blockCasimir_apply_of_mem_wt univ hv.1]
  have h0 : ∑ i, ∑ j, (if SameBlock univ i j ∧ i < j then e j i (e i j v) else 0) = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
      split_ifs with h
      · rw [hv.2 i j h.1 h.2, map_zero]
      · rfl
  rw [h0, smul_zero, add_zero]
  congr 1
  simp only [blockValue, blockPrec_univ, sameBlock_univ, true_and]
  push_cast
  rfl

/-! ## Bounds for majorized weights -/

theorem sum_le_sum_abs (l : Fin n → ℤ) (s : Finset (Fin n)) : ∑ j ∈ s, l j ≤ ∑ j, |l j| :=
  (sum_le_sum fun j _ => le_abs_self (l j)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)

theorem IsMajorizedBy.le_sum_abs {l ν : Fin n → ℤ} (h : IsMajorizedBy l ν) (k : Fin n) :
    ν k ≤ ∑ j, |l j| := by
  have := h.1 {k}
  rw [sum_singleton] at this
  exact this.trans (sum_le_sum_abs l _)

theorem IsMajorizedBy.neg_le {l ν : Fin n → ℤ} (h : IsMajorizedBy l ν) (k : Fin n) :
    -(2 * ∑ j, |l j|) ≤ ν k := by
  have h1 := (h.1 (univ.erase k)).trans (sum_le_sum_abs l _)
  have h2 : -∑ j, |l j| ≤ ∑ j, l j := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun j _ => neg_abs_le (l j)
  have h3 := h.2
  rw [← add_sum_erase _ _ (mem_univ k)] at h3
  linarith

/-! ## Unitary families -/

section Unitary

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {f : Fin n → Fin n → Module.End ℂ W}

open scoped InnerProductSpace

theorem IsUnitaryFamily.eq_zero_of_mem_wt_of_mem_iSup (hu : IsUnitaryFamily f)
    {s : Set (Fin n → ℤ)} {ν : Fin n → ℤ} (hν : ν ∉ s) {x : W} (hx : x ∈ wt f ν)
    (hx' : x ∈ ⨆ ν' ∈ s, wt f ν') : x = 0 := by
  have hle : (⨆ ν' ∈ s, wt f ν') ≤ (ℂ ∙ x)ᗮ := by
    refine iSup₂_le fun ν' hν' w hw => ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hu.inner_eq_zero_of_mem_wt (fun h => by subst h; exact hν hν') hx hw
  have h := hle hx'
  rwa [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at h

theorem isDominatedBy_of_mem_wt (hu : IsUnitaryFamily f) {l : Fin n → ℤ}
    (htop : wtDom f l = ⊤) {ν : Fin n → ℤ} {x : W} (hx : x ∈ wt f ν) (hx0 : x ≠ 0) :
    IsDominatedBy l ν := by
  by_contra h
  refine hx0 (hu.eq_zero_of_mem_wt_of_mem_iSup (s := {ν' | IsDominatedBy l ν'}) h hx ?_)
  change x ∈ wtDom f l
  rw [htop]
  trivial

/-- For a finite-dimensional unitary `𝔤𝔩_n` family spanned by the integer weight spaces
dominated by `l`, every integer weight with nonzero weight space is majorized by `l`. -/
theorem isMajorizedBy_of_mem_wt [FiniteDimensional ℂ W] (he : IsGLFamily f)
    (hu : IsUnitaryFamily f) {l : Fin n → ℤ} (htop : wtDom f l = ⊤) {ν : Fin n → ℤ} {x : W}
    (hx : x ∈ wt f ν) (hx0 : x ≠ 0) : IsMajorizedBy l ν := by
  refine ⟨fun S => ?_, (isDominatedBy_of_mem_wt hu htop hx hx0).2⟩
  obtain ⟨π, hπ⟩ := exists_perm_initial_segment S
  obtain ⟨y, hy, hy0⟩ := he.exists_mem_wt_comp_perm π hx hx0
  have hd := (isDominatedBy_of_mem_wt hu htop hy hy0).1 #S
  rw [← sum_perm_initial_segment S π hπ ν]
  exact hd

/-- A unitary `𝔤𝔩_n` family whose coefficient space is spanned by the integer weight spaces
dominated by the strictly decreasing weight `l`. The full Casimir acts by the scalar
`blockValue univ l`. The extension in `SpecialLinearGLExtension` is such a family for an
irreducible representation of `𝔰𝔩_n(ℂ)` with regular highest weight `l` and an
`𝔰𝔲(n)`-invariant inner product, using `c = (∑ l) / n`. -/
structure IsRegularWeightFamily (f : Fin n → Fin n → Module.End ℂ W) (l : Fin n → ℤ) :
    Prop where
  gl : IsGLFamily f
  unitary : IsUnitaryFamily f
  strictAnti : StrictAnti l
  wtDom_eq_top : wtDom f l = ⊤
  casimir : blockCasimir univ f = (blockValue univ l : ℂ) • 1

end Unitary

end WeightTheory

end Langlands.Archimedean
