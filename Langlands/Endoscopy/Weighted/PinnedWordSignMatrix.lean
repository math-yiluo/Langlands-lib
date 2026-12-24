import Langlands.GroupScheme.SplitExistence.SimpleWeyl

/-! # One integral sign for the Weyl conjugates of simple root operators of two data

Integral `SL₂`-data `S` and `S'` for the simple roots of two based root data with matched
Cartan integers give, for two words `w`, `w'` of simple roots and simple roots `i`, `j` with
`s_w α_i = s_{w'} α_j`, integral matrices `n_w E_i n_w⁻¹` and `n_{w'} E_j n_{w'}⁻¹` that differ
by a sign `±1`, and the same sign relates the corresponding matrices of `S'`.
-/

noncomputable section

open Matrix

namespace Langlands.Endoscopy.Weighted.PinnedWordSign

open Langlands.GroupScheme.SplitExistence

universe u v

/-! ### Block diagonal matrices -/

section Block

variable {R : Type*} {n n' : ℕ}

/-- The block diagonal matrix with blocks `A` and `A'`, indexed by `Fin (n + n')`. -/
def bd [Zero R] (A : Matrix (Fin n) (Fin n) R) (A' : Matrix (Fin n') (Fin n') R) :
    Matrix (Fin (n + n')) (Fin (n + n')) R :=
  (fromBlocks A 0 0 A').submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem bd_apply [Zero R] (A : Matrix (Fin n) (Fin n) R) (A' : Matrix (Fin n') (Fin n') R)
    (x y : Fin (n + n')) :
    bd A A' x y = fromBlocks A 0 0 A' (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) :=
  rfl

theorem bd_mul [Semiring R] (A B : Matrix (Fin n) (Fin n) R) (A' B' : Matrix (Fin n') (Fin n') R) :
    bd A A' * bd B B' = bd (A * B) (A' * B') := by
  rw [bd, bd, bd, submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem bd_one [Semiring R] : bd (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin n') (Fin n') R) = 1 := by
  rw [bd, fromBlocks_one, submatrix_one_equiv]

theorem bd_zero [Zero R] : bd (0 : Matrix (Fin n) (Fin n) R) (0 : Matrix (Fin n') (Fin n') R) = 0 := by
  rw [bd, fromBlocks_zero]
  rfl

theorem bd_add [AddZeroClass R] (A B : Matrix (Fin n) (Fin n) R)
    (A' B' : Matrix (Fin n') (Fin n') R) : bd A A' + bd B B' = bd (A + B) (A' + B') := by
  ext x y
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  rcases x with c | c <;> rcases y with d | d <;> simp [bd_apply]

theorem bd_sub [AddGroup R] (A B : Matrix (Fin n) (Fin n) R)
    (A' B' : Matrix (Fin n') (Fin n') R) : bd A A' - bd B B' = bd (A - B) (A' - B') := by
  ext x y
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  rcases x with c | c <;> rcases y with d | d <;> simp [bd_apply]

theorem bd_smul {S : Type*} [Zero R] [SMulZeroClass S R] (z : S) (A : Matrix (Fin n) (Fin n) R)
    (A' : Matrix (Fin n') (Fin n') R) : z • bd A A' = bd (z • A) (z • A') := by
  ext x y
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  rcases x with c | c <;> rcases y with d | d <;> simp [bd_apply]

theorem bd_map {S : Type*} [Zero R] [Zero S] (A : Matrix (Fin n) (Fin n) R)
    (A' : Matrix (Fin n') (Fin n') R) (f : R → S) (hf : f 0 = 0) :
    (bd A A').map f = bd (A.map f) (A'.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  rcases x with c | c <;> rcases y with d | d <;> simp [bd_apply, hf]

theorem bd_sum [AddCommMonoid R] {β : Type*} (s : Finset β) (A : β → Matrix (Fin n) (Fin n) R)
    (A' : β → Matrix (Fin n') (Fin n') R) :
    ∑ k ∈ s, bd (A k) (A' k) = bd (∑ k ∈ s, A k) (∑ k ∈ s, A' k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bd_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih,
      bd_add]

theorem bd_eq_iff [Zero R] {A B : Matrix (Fin n) (Fin n) R} {A' B' : Matrix (Fin n') (Fin n') R} :
    bd A A' = bd B B' ↔ A = B ∧ A' = B' := by
  constructor
  · intro h
    have h' : fromBlocks A 0 0 A' = fromBlocks B 0 0 B' := by
      ext x y
      have := congrFun (congrFun h (finSumFinEquiv x)) (finSumFinEquiv y)
      simpa only [bd_apply, Equiv.symm_apply_apply] using this
    obtain ⟨h1, -, -, h4⟩ := fromBlocks_inj.mp h'
    exact ⟨h1, h4⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem bd_diagonal [Zero R] (d : Fin n → R) (d' : Fin n' → R) :
    bd (diagonal d) (diagonal d') = diagonal fun x => Sum.elim d d' (finSumFinEquiv.symm x) := by
  ext x y
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  rcases x with c | c <;> rcases y with e | e <;>
    simp only [bd_apply, Equiv.symm_apply_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq] <;>
    simp [diagonal_apply]

/-- The block diagonal family of two divided-power families. -/
theorem isDividedPowerFamily_bd {E : ℕ → Matrix (Fin n) (Fin n) ℤ}
    {E' : ℕ → Matrix (Fin n') (Fin n') ℤ} (hE : IsDividedPowerFamily E)
    (hE' : IsDividedPowerFamily E') :
    IsDividedPowerFamily (n := n + n') fun k => bd (E k) (E' k) where
  zero := by rw [hE.zero, hE'.zero, bd_one]
  mul a c := by rw [bd_mul, hE.mul, hE'.mul, bd_smul]
  eq_zero k hk := by rw [hE.eq_zero k (by omega), hE'.eq_zero k (by omega), bd_zero]

theorem divExp_eq_sum_range {E : ℕ → Matrix (Fin n) (Fin n) ℤ} (hE : IsDividedPowerFamily E)
    {S : Type*} [CommRing S] (s : S) {N : ℕ} (hN : n ≤ N) :
    divExp E s = ∑ k ∈ Finset.range (N + 1), s ^ k • (E k).map (Int.castRingHom S) := by
  rw [divExp]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [hE.eq_zero k (by omega), Matrix.map_zero _ (map_zero _), smul_zero]

/-- The truncated exponential of a block diagonal family is block diagonal. -/
theorem divExp_bd {E : ℕ → Matrix (Fin n) (Fin n) ℤ} {E' : ℕ → Matrix (Fin n') (Fin n') ℤ}
    (hE : IsDividedPowerFamily E) (hE' : IsDividedPowerFamily E') {S : Type*} [CommRing S]
    (s : S) :
    divExp (n := n + n') (fun k => bd (E k) (E' k)) s = bd (divExp E s) (divExp E' s) := by
  rw [divExp_eq_sum_range hE s (N := n + n') (by omega),
    divExp_eq_sum_range hE' s (N := n + n') (by omega), divExp, ← bd_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bd_map _ _ _ (map_zero _), bd_smul]

end Block

/-! ### The joint weight lattice and the joint Lie algebra -/

section Joint

open Classical

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  (S : SimpleRootData P b)
  {J' X' Y' : Type v} [AddCommGroup X'] [AddCommGroup Y'] {P' : RootDatum J' X' Y'}
  {b' : P'.Base} (S' : SimpleRootData P' b') (β : b.support ≃ b'.support)

/-- The subgroup of `X × X'` generated by the differences `(α_a, -α'_{β a})` of matched simple
roots. -/
def rootRel : AddSubgroup (X × X') :=
  AddSubgroup.closure (Set.range fun a : b.support => (P.root a, -P'.root (β a)))

/-- The joint weight lattice `(X × X') / ⟨(α_a, -α'_{β a})⟩`, in which matched simple roots of
the two data become equal. -/
abbrev JointLat : Type (max u v) := (X × X') ⧸ rootRel β

/-- The image of `X` in the joint weight lattice. -/
def mkL : X →+ JointLat β := (QuotientAddGroup.mk' (rootRel β)).comp (AddMonoidHom.inl X X')

/-- The image of `X'` in the joint weight lattice. -/
def mkR : X' →+ JointLat β := (QuotientAddGroup.mk' (rootRel β)).comp (AddMonoidHom.inr X X')

theorem mkL_root (a : b.support) : mkL β (P.root a) = mkR β (P'.root (β a)) := by
  simp only [mkL, mkR, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    AddMonoidHom.inl_apply, AddMonoidHom.inr_apply]
  rw [QuotientAddGroup.eq_iff_sub_mem, Prod.mk_sub_mk, sub_zero, zero_sub]
  exact AddSubgroup.subset_closure ⟨a, rfl⟩

/-- The matched simple roots `α'_{β a}` are linearly independent over `ℤ`. -/
theorem eq_zero_of_sum_root (n : b.support → ℤ) (h : ∑ a, n a • P'.root (β a) = 0) :
    n = 0 := by
  have h' : ∑ a', n (β.symm a') • P'.root a' = ∑ a', (0 : b'.support → ℤ) a' • P'.root a' := by
    rw [← β.sum_comp]
    simpa using h
  funext a
  simpa using congrFun (coeff_eq_of_sum_eq h') (β a)

theorem mkL_injective : Function.Injective (mkL β) := by
  intro x y h
  simp only [mkL, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    AddMonoidHom.inl_apply] at h
  rw [QuotientAddGroup.eq_iff_sub_mem, Prod.mk_sub_mk, sub_zero, rootRel,
    AddSubgroup.mem_closure_range_iff_of_fintype] at h
  obtain ⟨n, hn⟩ := h
  have h1 := congrArg Prod.fst hn
  have h2 := congrArg Prod.snd hn
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_neg,
    Finset.sum_neg_distrib] at h1 h2
  have hn0 := eq_zero_of_sum_root β n (neg_eq_zero.mp h2.symm)
  subst hn0
  simpa [sub_eq_zero] using h1

/-- The weights of the block diagonal representation, in the joint weight lattice. -/
def jointWt (x : Fin (S.n + S'.n)) : JointLat β :=
  Sum.elim (fun c => mkL β (S.wt c)) (fun c => mkR β (S'.wt c)) (finSumFinEquiv.symm x)

theorem isWtHom_bd {R : Type*} [Zero R] {μ : X} {μ' : X'} {ν : JointLat β}
    {A : Matrix (Fin S.n) (Fin S.n) R} {A' : Matrix (Fin S'.n) (Fin S'.n) R}
    (hA : IsWtHom S.wt μ A) (hA' : IsWtHom S'.wt μ' A') (hμ : mkL β μ = ν)
    (hμ' : mkR β μ' = ν) : IsWtHom (jointWt S S' β) ν (bd A A') := by
  intro x y h
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  rcases x with c | c <;> rcases y with d | d <;> simp only [bd_apply, jointWt,
    Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, ne_eq, not_true_eq_false, Sum.elim_inl,
    Sum.elim_inr] at h ⊢
  · rw [hA c d h, map_add, hμ]
  · rw [hA' c d h, map_add, hμ']

/-- The character `⟨·, α_a^∨⟩ + ⟨·, α'_{β a}^∨⟩` of the joint weight lattice; it is well
defined since matched simple roots have the same Cartan integers. -/
def jointChar (hC : ∀ a c : b.support, P.pairing a c = P'.pairing (β a) (β c)) (a : b.support) :
    JointLat β →+ ℚ :=
  QuotientAddGroup.lift (rootRel β)
    ((SimpleRootData.corootChar a).comp (AddMonoidHom.fst X X') +
      (SimpleRootData.corootChar (β a)).comp (AddMonoidHom.snd X X'))
    (by
      rw [rootRel, AddSubgroup.closure_le]
      rintro _ ⟨c, rfl⟩
      simp [SimpleRootData.corootChar, RootPairing.root_coroot_eq_pairing, hC c a])

/-- The block diagonal operators `E_a ⊕ E'_{β a}` and `F_a ⊕ F'_{β a}`, as generators of a
rational Lie algebra with a triangular weight structure over the joint weight lattice. -/
def jointGens (hC : ∀ a c : b.support, P.pairing a c = P'.pairing (β a) (β c)) :
    LieGens (jointWt S S' β) b.support where
  α a := mkL β (P.root a)
  e a := (bd (S.E a 1) (S'.E (β a) 1)).map (Int.castRingHom ℚ)
  f a := (bd (S.F a 1) (S'.F (β a) 1)).map (Int.castRingHom ℚ)
  χ := jointChar β hC
  coeff_inj c d h := by
    simp only [← map_zsmul, ← map_sum] at h
    exact coeff_eq_of_sum_eq (mkL_injective β h)
  e_wt a := by
    rw [bd_map _ _ _ (map_zero _)]
    exact isWtHom_bd S S' β (by simpa using (S.isWtHom_E a 1).map (Int.castRingHom ℚ))
      (by simpa using (S'.isWtHom_E (β a) 1).map (Int.castRingHom ℚ)) rfl (mkL_root β a).symm
  f_wt a := by
    rw [bd_map _ _ _ (map_zero _)]
    exact isWtHom_bd S S' β (by simpa using (S.isWtHom_F a 1).map (Int.castRingHom ℚ))
      (by simpa using (S'.isWtHom_F (β a) 1).map (Int.castRingHom ℚ)) (map_neg _ _)
      (by rw [mkL_root, map_neg])
  e_f a a' := by
    rw [matAd_apply, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_sub _ (map_sub (Int.castRingHom ℚ)), bd_mul, bd_mul, bd_sub]
    split_ifs with h
    · subst h
      rw [S.E_F_same, S'.E_F_same, bd_diagonal, Matrix.diagonal_map (map_zero _)]
      unfold charDiag
      congr 1
      funext x
      obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := S.n) (n := S'.n)).surjective x
      rcases x with c | c <;> simp [jointWt, jointChar, mkL, mkR, SimpleRootData.corootChar]
    · rw [S.E_F_comm a a' h, S'.E_F_comm (β a) (β a') (β.injective.ne h), sub_self, sub_self,
        bd_zero, Matrix.map_zero _ (map_zero _)]

variable (hC : ∀ a c : b.support, P.pairing a c = P'.pairing (β a) (β c))

theorem jointGens_e (a : b.support) :
    (jointGens S S' β hC).e a = (bd (S.E a 1) (S'.E (β a) 1)).map (Int.castRingHom ℚ) :=
  rfl

theorem jointGens_α (a : b.support) : (jointGens S S' β hC).α a = mkL β (P.root a) :=
  rfl

/-! ### Conjugation by the joint Weyl elements -/

theorem map_bd_weylMat (a : b.support) :
    (bd (S.weylMat a) (S'.weylMat (β a))).map (Int.castRingHom ℚ) =
      divExp (n := S.n + S'.n) (fun k => bd (S.E a k) (S'.E (β a) k)) (1 : ℚ) *
        divExp (n := S.n + S'.n) (fun k => bd (S.F a k) (S'.F (β a) k)) (-1 : ℚ) *
          divExp (n := S.n + S'.n) (fun k => bd (S.E a k) (S'.E (β a) k)) (1 : ℚ) := by
  rw [divExp_bd (S.isDividedPowerFamily_E a) (S'.isDividedPowerFamily_E (β a)),
    divExp_bd (S.isDividedPowerFamily_F a) (S'.isDividedPowerFamily_F (β a)), bd_mul, bd_mul,
    bd_map _ _ _ (map_zero _), S.map_weylMat_eq, S'.map_weylMat_eq]

theorem map_bd_weylMatInv (a : b.support) :
    (bd (S.weylMatInv a) (S'.weylMatInv (β a))).map (Int.castRingHom ℚ) =
      divExp (n := S.n + S'.n) (fun k => bd (S.E a k) (S'.E (β a) k)) (-1 : ℚ) *
        divExp (n := S.n + S'.n) (fun k => bd (S.F a k) (S'.F (β a) k)) (1 : ℚ) *
          divExp (n := S.n + S'.n) (fun k => bd (S.E a k) (S'.E (β a) k)) (-1 : ℚ) := by
  rw [divExp_bd (S.isDividedPowerFamily_E a) (S'.isDividedPowerFamily_E (β a)),
    divExp_bd (S.isDividedPowerFamily_F a) (S'.isDividedPowerFamily_F (β a)), bd_mul, bd_mul,
    bd_map _ _ _ (map_zero _), S.map_weylMatInv_eq, S'.map_weylMatInv_eq]

theorem joint_weylMat_conj_mem (a : b.support) {x : Matrix (Fin (S.n + S'.n)) (Fin (S.n + S'.n)) ℚ}
    (hx : x ∈ (jointGens S S' β hC).lieSpan) :
    (bd (S.weylMat a) (S'.weylMat (β a))).map (Int.castRingHom ℚ) * x *
      (bd (S.weylMatInv a) (S'.weylMatInv (β a))).map (Int.castRingHom ℚ) ∈
        (jointGens S S' β hC).lieSpan := by
  rw [map_bd_weylMat, map_bd_weylMatInv]
  have hE := isDividedPowerFamily_bd (S.isDividedPowerFamily_E a)
    (S'.isDividedPowerFamily_E (β a))
  have hF := isDividedPowerFamily_bd (S.isDividedPowerFamily_F a)
    (S'.isDividedPowerFamily_F (β a))
  have h1 := divExp_conj_mem hE (fun _ hy => (jointGens S S' β hC).matAd_e_mem a hy) 1 hx
  have h2 := divExp_conj_mem hF (fun _ hy => (jointGens S S' β hC).matAd_f_mem a hy) (-1) h1
  rw [neg_neg] at h2
  have h3 := divExp_conj_mem hE (fun _ hy => (jointGens S S' β hC).matAd_e_mem a hy) 1 h2
  convert h3 using 1
  simp only [Matrix.mul_assoc]

theorem joint_weylMatInv_conj_mem (a : b.support)
    {x : Matrix (Fin (S.n + S'.n)) (Fin (S.n + S'.n)) ℚ}
    (hx : x ∈ (jointGens S S' β hC).lieSpan) :
    (bd (S.weylMatInv a) (S'.weylMatInv (β a))).map (Int.castRingHom ℚ) * x *
      (bd (S.weylMat a) (S'.weylMat (β a))).map (Int.castRingHom ℚ) ∈
        (jointGens S S' β hC).lieSpan := by
  rw [map_bd_weylMat, map_bd_weylMatInv]
  have hE := isDividedPowerFamily_bd (S.isDividedPowerFamily_E a)
    (S'.isDividedPowerFamily_E (β a))
  have hF := isDividedPowerFamily_bd (S.isDividedPowerFamily_F a)
    (S'.isDividedPowerFamily_F (β a))
  have h1 := divExp_conj_mem hE (fun _ hy => (jointGens S S' β hC).matAd_e_mem a hy) (-1) hx
  rw [neg_neg] at h1
  have h2 := divExp_conj_mem hF (fun _ hy => (jointGens S S' β hC).matAd_f_mem a hy) 1 h1
  have h3 := divExp_conj_mem hE (fun _ hy => (jointGens S S' β hC).matAd_e_mem a hy) (-1) h2
  rw [neg_neg] at h3
  convert h3 using 1
  simp only [Matrix.mul_assoc]

theorem joint_wordMat_conj_mem (w : List b.support)
    {x : Matrix (Fin (S.n + S'.n)) (Fin (S.n + S'.n)) ℚ}
    (hx : x ∈ (jointGens S S' β hC).lieSpan) :
    (bd (S.wordMat w) (S'.wordMat (w.map β))).map (Int.castRingHom ℚ) * x *
      (bd (S.wordMatInv w) (S'.wordMatInv (w.map β))).map (Int.castRingHom ℚ) ∈
        (jointGens S S' β hC).lieSpan := by
  induction w generalizing x with
  | nil =>
    simpa [SimpleRootData.wordMat, SimpleRootData.wordMatInv, bd_one] using hx
  | cons a w ih =>
    have h := joint_weylMat_conj_mem S S' β hC a (ih hx)
    convert h using 1
    simp only [List.map_cons, SimpleRootData.wordMat, SimpleRootData.wordMatInv, ← bd_mul,
      Matrix.map_mul, Matrix.mul_assoc]

theorem joint_wordMatInv_conj_mem (w : List b.support)
    {x : Matrix (Fin (S.n + S'.n)) (Fin (S.n + S'.n)) ℚ}
    (hx : x ∈ (jointGens S S' β hC).lieSpan) :
    (bd (S.wordMatInv w) (S'.wordMatInv (w.map β))).map (Int.castRingHom ℚ) * x *
      (bd (S.wordMat w) (S'.wordMat (w.map β))).map (Int.castRingHom ℚ) ∈
        (jointGens S S' β hC).lieSpan := by
  induction w generalizing x with
  | nil =>
    simpa [SimpleRootData.wordMat, SimpleRootData.wordMatInv, bd_one] using hx
  | cons a w ih =>
    have h := ih (joint_weylMatInv_conj_mem S S' β hC a hx)
    convert h using 1
    simp only [List.map_cons, SimpleRootData.wordMat, SimpleRootData.wordMatInv, ← bd_mul,
      Matrix.map_mul, Matrix.mul_assoc]

/-! ### Matched expansions of Weyl images of simple roots -/

/-- A word of simple reflections applied to a simple root gives the same integral expansion in
the simple roots of both data. -/
theorem exists_coeff_word (hC : ∀ a c : b.support, P.pairing a c = P'.pairing (β a) (β c))
    (w : List b.support) (i : b.support) :
    ∃ c : b.support → ℤ, weylWord P b w (P.root i) = ∑ a, c a • P.root a ∧
      weylWord P' b' (w.map β) (P'.root (β i)) = ∑ a, c a • P'.root (β a) := by
  induction w with
  | nil =>
    refine ⟨fun a => if a = i then 1 else 0, ?_, ?_⟩ <;> simp [ite_smul]
  | cons k w ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    refine ⟨fun a => c a - if a = k then ∑ t, c t * P.pairing t k else 0, ?_, ?_⟩
    · rw [weylWord_cons, hc, RootPairing.reflection_apply]
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      congr 2
      simp [map_sum, RootPairing.root_coroot_eq_pairing]
    · rw [List.map_cons, weylWord_cons, hc', RootPairing.reflection_apply]
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      congr 2
      simp [map_sum, RootPairing.root_coroot_eq_pairing, hC]

/-! ### The common sign -/

theorem eq_conj_of_conj_eq {m : ℕ} {g g' Z A : Matrix (Fin m) (Fin m) ℤ} (hg : g * g' = 1)
    (h : g' * Z * g = A) : Z = g * A * g' := by
  rw [← h]
  simp only [← Matrix.mul_assoc, hg, Matrix.one_mul]
  rw [Matrix.mul_assoc, hg, Matrix.mul_one]

/-- **One sign for two data.** If `s_w α_i = s_{w'} α_j`, then `n_w E_i n_w⁻¹` and
`n_{w'} E_j n_{w'}⁻¹` differ by a sign `z = ±1`, and the same sign relates the corresponding
matrices of the matched data `S'`. -/
theorem exists_sign (hC : ∀ a c : b.support, P.pairing a c = P'.pairing (β a) (β c))
    (w w' : List b.support) (i j : b.support)
    (h : weylWord P b w (P.root i) = weylWord P b w' (P.root j)) :
    ∃ z : ℤˣ, S.wordMat w * S.E i 1 * S.wordMatInv w =
        (z : ℤ) • (S.wordMat w' * S.E j 1 * S.wordMatInv w') ∧
      S'.wordMat (w.map β) * S'.E (β i) 1 * S'.wordMatInv (w.map β) =
        (z : ℤ) • (S'.wordMat (w'.map β) * S'.E (β j) 1 * S'.wordMatInv (w'.map β)) := by
  have h' : weylWord P' b' (w.map β) (P'.root (β i)) =
      weylWord P' b' (w'.map β) (P'.root (β j)) := by
    obtain ⟨c, hc, hc'⟩ := exists_coeff_word β hC w i
    obtain ⟨d, hd, hd'⟩ := exists_coeff_word β hC w' j
    rw [hc', hd', coeff_eq_of_sum_eq (hc.symm.trans (h.trans hd))]
  set Z := S.wordMatInv w' * (S.wordMat w * S.E i 1 * S.wordMatInv w) * S.wordMat w' with hZ
  set Z' := S'.wordMatInv (w'.map β) *
    (S'.wordMat (w.map β) * S'.E (β i) 1 * S'.wordMatInv (w.map β)) * S'.wordMat (w'.map β)
    with hZ'
  have hmem : (bd Z Z').map (Int.castRingHom ℚ) ∈ (jointGens S S' β hC).lieSpan := by
    have := joint_wordMatInv_conj_mem S S' β hC w'
      (joint_wordMat_conj_mem S S' β hC w ((jointGens S S' β hC).e_mem i))
    convert this using 1
    simp only [hZ, hZ', jointGens_e, ← Matrix.map_mul, bd_mul]
  have hwt : IsWtHom (jointWt S S' β) ((jointGens S S' β hC).α j)
      ((bd Z Z').map (Int.castRingHom ℚ)) := by
    rw [bd_map _ _ _ (map_zero _), jointGens_α]
    refine isWtHom_bd S S' β (μ := P.root j) (μ' := P'.root (β j)) ?_ ?_ rfl
      (mkL_root β j).symm
    · have := S.isWtHom_wordMatInv_conj w'
        (S.isWtHom_wordMat_conj w ((S.isWtHom_E i 1).map (Int.castRingHom ℚ)))
      rw [one_smul, h, LinearEquiv.symm_apply_apply] at this
      simpa only [hZ, Matrix.map_mul] using this
    · have := S'.isWtHom_wordMatInv_conj (w'.map β)
        (S'.isWtHom_wordMat_conj (w.map β) ((S'.isWtHom_E (β i) 1).map (Int.castRingHom ℚ)))
      rw [one_smul, h', LinearEquiv.symm_apply_apply] at this
      simpa only [hZ', Matrix.map_mul] using this
  obtain ⟨q, hq⟩ := (jointGens S S' β hC).exists_eq_smul_e_of_isWtHom hmem j hwt
  rw [jointGens_e, bd_map _ _ _ (map_zero _), bd_map _ _ _ (map_zero _), bd_smul,
    bd_eq_iff] at hq
  have hZp : ∀ p : ℕ, p.Prime → Z.map (Int.castRingHom (ZMod p)) ≠ 0 := fun p hp =>
    map_conj_ne_zero _ (S.wordMat_mul_wordMatInv w')
      (map_conj_ne_zero _ (S.wordMatInv_mul_wordMat w) (S.E_one_map_ne_zero i p hp))
  have hZp' : ∀ p : ℕ, p.Prime → Z'.map (Int.castRingHom (ZMod p)) ≠ 0 := fun p hp =>
    map_conj_ne_zero _ (S'.wordMat_mul_wordMatInv (w'.map β))
      (map_conj_ne_zero _ (S'.wordMatInv_mul_wordMat (w.map β))
        (S'.E_one_map_ne_zero (β i) p hp))
  obtain ⟨z, hz, hqz, hZz⟩ := eq_one_or_eq_neg_one_of_map_eq_smul hZp
    (S.E_one_map_ne_zero j) hq.1
  obtain ⟨z', -, hqz', hZz'⟩ := eq_one_or_eq_neg_one_of_map_eq_smul hZp'
    (S'.E_one_map_ne_zero (β j)) hq.2
  have hzz : z' = z := by exact_mod_cast hqz'.symm.trans hqz
  rw [hzz] at hZz'
  refine ⟨(Int.isUnit_iff.mpr hz).unit, ?_, ?_⟩
  · rw [IsUnit.unit_spec, eq_conj_of_conj_eq (S.wordMat_mul_wordMatInv w')
      (Z := S.wordMat w * S.E i 1 * S.wordMatInv w) (A := z • S.E j 1) hZz,
      Matrix.mul_smul, Matrix.smul_mul]
  · rw [IsUnit.unit_spec, eq_conj_of_conj_eq (S'.wordMat_mul_wordMatInv (w'.map β))
      (Z := S'.wordMat (w.map β) * S'.E (β i) 1 * S'.wordMatInv (w.map β))
      (A := z • S'.E (β j) 1) hZz', Matrix.mul_smul, Matrix.smul_mul]

end Joint

end Langlands.Endoscopy.Weighted.PinnedWordSign
