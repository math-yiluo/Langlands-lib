import Langlands.Cohomology.ArtinComparison.CechInsertIndex

/-! # Removing members of a cover from Čech cocycles

Let `P` be an abelian presheaf, `U` a family of opens indexed by a linear order and `k` an index.
Suppose the restriction maps `P(U_τ) → P(U_τ ∩ U k)`, for the tuples `τ` not containing `k`,
have left inverses `R_τ` compatible with restriction. Then `(H c)(τ) = (-1)ᵖ R_τ(c(τ ∪ {k}))`
(`p` the position of `k` in `τ ∪ {k}`) is a homotopy: for every cochain `c`, the cochain
`c - δ(H c)` differs from `c` by a coboundary and has the same differential; when `c` is a cocycle,
`c - δ(H c)` is a cocycle that vanishes on the tuples not containing `k`. Doing this for every
member of a finite cover turns a cocycle of positive degree into a cohomologous cocycle that
vanishes away from the tuples containing every index; strictly below the top degree it is zero,
so every cocycle of positive degree below the top degree is a coboundary. -/

open CategoryTheory Opposite TopologicalSpace

namespace Langlands.Cohomology.ArtinComparison

universe u v w

variable {X : TopCat.{u}} {ι : Type w} [LinearOrder ι]

theorem mem_cechOpen_iff_range {U : ι → Opens X} {Z : Opens X} {q : ℕ} {σ : Fin (q + 1) ↪o ι}
    {x : X} : x ∈ cechOpen U Z σ ↔ (∀ i ∈ Set.range σ, x ∈ U i) ∧ x ∈ Z := by
  rw [cechOpen, ← SetLike.mem_coe, Opens.coe_inf, Opens.coe_iInf]
  simp only [Set.mem_inter_iff, Set.mem_iInter, SetLike.mem_coe, Set.forall_mem_range]

theorem cechOpen_le_of_range_subset (U : ι → Opens X) (Z : Opens X) {q q' : ℕ}
    {σ : Fin (q + 1) ↪o ι} {σ' : Fin (q' + 1) ↪o ι} (h : Set.range σ ⊆ Set.range σ') :
    cechOpen U Z σ' ≤ cechOpen U Z σ := fun x hx => by
  rw [mem_cechOpen_iff_range] at hx ⊢
  exact ⟨fun i hi => hx.1 i (h hi), hx.2⟩

theorem mem_cechOpen_cechInsert {U : ι → Opens X} {Z : Opens X} {k : ι} {q : ℕ}
    {τ : Fin (q + 1) ↪o ι} {hk : k ∉ Set.range τ} {x : X} :
    x ∈ cechOpen U Z (cechInsert k τ hk) ↔ x ∈ cechOpen U Z τ ∧ x ∈ U k := by
  rw [mem_cechOpen_iff_range, mem_cechOpen_iff_range, range_cechInsert, Set.forall_mem_insert]
  tauto

theorem cechOpen_cechInsert_le (U : ι → Opens X) (Z : Opens X) (k : ι) {q : ℕ}
    (τ : Fin (q + 1) ↪o ι) (hk : k ∉ Set.range τ) :
    cechOpen U Z (cechInsert k τ hk) ≤ cechOpen U Z τ := fun _ hx =>
  (mem_cechOpen_cechInsert.1 hx).1

theorem cechOpen_cechInsert_mono (U : ι → Opens X) (Z : Opens X) (k : ι) {q q' : ℕ}
    {τ : Fin (q + 1) ↪o ι} {τ' : Fin (q' + 1) ↪o ι} (hk : k ∉ Set.range τ)
    (hk' : k ∉ Set.range τ') (h : cechOpen U Z τ' ≤ cechOpen U Z τ) :
    cechOpen U Z (cechInsert k τ' hk') ≤ cechOpen U Z (cechInsert k τ hk) := fun _ hx => by
  rw [mem_cechOpen_cechInsert] at hx ⊢
  exact ⟨h hx.1, hx.2⟩

theorem not_mem_range_cechFace_of_eq {k : ι} {q : ℕ} {σ : Fin (q + 2) ↪o ι} {p : Fin (q + 2)}
    (hp : σ p = k) : k ∉ Set.range (cechFace σ p) :=
  hp ▸ not_mem_range_cechFace σ p

theorem eq_cechInsert_cechFace_of_eq {k : ι} {q : ℕ} {σ : Fin (q + 2) ↪o ι} {p : Fin (q + 2)}
    (hp : σ p = k) : σ = cechInsert k (cechFace σ p) (not_mem_range_cechFace_of_eq hp) := by
  subst hp
  exact eq_cechInsert_cechFace σ p

theorem cechPos_cechFace_of_eq {k : ι} {q : ℕ} {σ : Fin (q + 2) ↪o ι} {p : Fin (q + 2)}
    (hp : σ p = k) : cechPos k (cechFace σ p) = p := by
  subst hp
  exact cechPos_cechFace σ p

variable (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v})

/-- Restriction to the same open is the identity. -/
theorem presheafRes_refl {W : Opens X} (x : P.obj (op W)) : presheafRes P (le_refl W) x = x := by
  change (P.map (𝟙 (op W))).hom x = x
  rw [P.map_id]
  rfl

variable (U : ι → Opens X) (Z : Opens X) (k : ι)

/-- Left inverses `R_τ` of the restriction maps `P(U_τ) → P(U_τ ∩ U k)`, for the tuples `τ` not
containing `k`, that commute with restriction. Here `U_τ` is the open `cechOpen U Z τ`, and
`U_τ ∩ U k` is written as `cechOpen U Z (cechInsert k τ hk)`. -/
structure CechRestrictionRetraction where
  /-- The left inverse of restriction from `U_τ` to `U_τ ∩ U k`. -/
  retr : ∀ {q : ℕ} (τ : Fin (q + 1) ↪o ι) (hk : k ∉ Set.range τ),
    P.obj (op (cechOpen U Z (cechInsert k τ hk))) →+ P.obj (op (cechOpen U Z τ))
  /-- `R_τ` is a left inverse of restriction. -/
  retr_res : ∀ {q : ℕ} (τ : Fin (q + 1) ↪o ι) (hk : k ∉ Set.range τ)
    (g : P.obj (op (cechOpen U Z τ))),
    retr τ hk (presheafRes P (cechOpen_cechInsert_le U Z k τ hk) g) = g
  /-- `R_τ` commutes with restriction. -/
  res_retr : ∀ {q q' : ℕ} (τ : Fin (q + 1) ↪o ι) (hk : k ∉ Set.range τ)
    (τ' : Fin (q' + 1) ↪o ι) (hk' : k ∉ Set.range τ') (h : cechOpen U Z τ' ≤ cechOpen U Z τ)
    (g : P.obj (op (cechOpen U Z (cechInsert k τ hk)))),
    presheafRes P h (retr τ hk g) =
      retr τ' hk' (presheafRes P (cechOpen_cechInsert_mono U Z k hk hk' h) g)

variable {P U Z k}

open scoped Classical in
/-- The homotopy `(H c)(τ) = (-1)ᵖ R_τ(c(τ ∪ {k}))` for `k ∉ τ`, `p` the position of `k` in
`τ ∪ {k}`, and `(H c)(τ) = 0` for `k ∈ τ`. -/
def cechRetractionHomotopy (R : CechRestrictionRetraction P U Z k) (q : ℕ) :
    CechCochain P U Z (q + 1) →+ CechCochain P U Z q where
  toFun c τ := if hk : k ∈ Set.range τ then 0 else
    ((-1 : ℤ) ^ (cechPos k τ : ℕ)) • R.retr τ hk (c (cechInsert k τ hk))
  map_zero' := by
    funext τ
    split_ifs <;> simp
  map_add' c c' := by
    funext τ
    simp only [Pi.add_apply]
    split_ifs <;> simp [smul_add]

theorem cechRetractionHomotopy_apply_of_mem (R : CechRestrictionRetraction P U Z k) {q : ℕ}
    (c : CechCochain P U Z (q + 1)) (τ : Fin (q + 1) ↪o ι) (hk : k ∈ Set.range τ) :
    cechRetractionHomotopy R q c τ = 0 := by
  simp only [cechRetractionHomotopy, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs
  rfl

theorem cechRetractionHomotopy_apply_of_not_mem (R : CechRestrictionRetraction P U Z k) {q : ℕ}
    (c : CechCochain P U Z (q + 1)) (τ : Fin (q + 1) ↪o ι) (hk : k ∉ Set.range τ) :
    cechRetractionHomotopy R q c τ =
      ((-1 : ℤ) ^ (cechPos k τ : ℕ)) • R.retr τ hk (c (cechInsert k τ hk)) := by
  simp only [cechRetractionHomotopy, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs
  rfl

/-- For a cocycle `c` and a tuple not containing `k`, the differential of the homotopy of `c` is
`c` on that tuple. -/
theorem cechDiff_cechRetractionHomotopy_of_not_mem (R : CechRestrictionRetraction P U Z k)
    {q : ℕ} (c : CechCochain P U Z (q + 1)) (hc : cechDiff P U Z (q + 1) c = 0)
    (σ : Fin (q + 2) ↪o ι) (hk : k ∉ Set.range σ) :
    cechDiff P U Z q (cechRetractionHomotopy R q c) σ = c σ := by
  have hkj : ∀ j, k ∉ Set.range (cechFace σ j) := fun j h => by
    rw [range_cechFace] at h
    exact hk h.1
  have e1 : ∀ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      presheafRes P (cechOpen_le_face U Z σ j) (cechRetractionHomotopy R q c (cechFace σ j)) =
      R.retr σ hk (((-1 : ℤ) ^ ((j : ℕ) + (cechPos k (cechFace σ j) : ℕ))) •
        presheafRes P (cechOpen_cechInsert_mono U Z k (hkj j) hk (cechOpen_le_face U Z σ j))
          (c (cechInsert k (cechFace σ j) (hkj j)))) := by
    intro j
    rw [cechRetractionHomotopy_apply_of_not_mem R c _ (hkj j), map_zsmul,
      R.res_retr (cechFace σ j) (hkj j) σ hk, smul_smul, ← pow_add, map_zsmul]
  rw [cechDiff_apply]
  simp only [e1, ← map_sum]
  have hcoc := congrFun hc (cechInsert k σ hk)
  rw [cechDiff_apply, Fin.sum_univ_succAbove _ (cechPos k σ)] at hcoc
  have e2 : ∀ j : Fin (q + 2), presheafRes P (cechOpen_le_face U Z (cechInsert k σ hk)
      ((cechPos k σ).succAbove j)) (c (cechFace (cechInsert k σ hk) ((cechPos k σ).succAbove j))) =
      presheafRes P (cechOpen_cechInsert_mono U Z k (hkj j) hk (cechOpen_le_face U Z σ j))
        (c (cechInsert k (cechFace σ j) (hkj j))) := fun j =>
    presheafRes_cochain_congr P c (cechFace_cechInsert_succAbove k σ hk j (hkj j)) _ _
  have e3 : presheafRes P (cechOpen_le_face U Z (cechInsert k σ hk) (cechPos k σ))
      (c (cechFace (cechInsert k σ hk) (cechPos k σ))) =
      presheafRes P (cechOpen_cechInsert_le U Z k σ hk) (c σ) :=
    presheafRes_cochain_congr P c (cechFace_cechInsert_cechPos k σ hk) _ _
  simp only [e2, e3, Pi.zero_apply] at hcoc
  set A := presheafRes P (cechOpen_cechInsert_le U Z k σ hk) (c σ) with hA
  set B := fun j : Fin (q + 2) =>
    presheafRes P (cechOpen_cechInsert_mono U Z k (hkj j) hk (cechOpen_le_face U Z σ j))
      (c (cechInsert k (cechFace σ j) (hkj j))) with hB
  have hsign : ∀ j : Fin (q + 2), ((-1 : ℤ) ^ ((j : ℕ) + (cechPos k (cechFace σ j) : ℕ))) =
      -((-1 : ℤ) ^ (cechPos k σ : ℕ)) * (-1) ^ ((cechPos k σ).succAbove j : ℕ) := by
    intro j
    rw [← neg_neg ((-1 : ℤ) ^ ((j : ℕ) + _)), ← neg_one_pow_cechPos_succAbove, pow_add]
    ring
  have hsum : ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (((cechPos k σ).succAbove j : ℕ))) • B j =
      -(((-1 : ℤ) ^ (cechPos k σ : ℕ)) • A) := by
    exact eq_neg_iff_add_eq_zero.2 ((add_comm _ _).trans hcoc)
  have key : ∑ j : Fin (q + 2),
      ((-1 : ℤ) ^ ((j : ℕ) + (cechPos k (cechFace σ j) : ℕ))) • B j = A := by
    simp_rw [hsign, mul_smul]
    rw [← Finset.smul_sum, hsum, smul_neg, neg_smul, neg_neg, smul_smul, ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, one_smul]
  change R.retr σ hk (∑ j : Fin (q + 2),
      ((-1 : ℤ) ^ ((j : ℕ) + (cechPos k (cechFace σ j) : ℕ))) • B j) = c σ
  rw [key, hA]
  exact R.retr_res σ hk (c σ)

/-- On a tuple `σ` containing `k`, at position `p`, the differential of the homotopy of a cochain
`c` is the restriction of `R_{σ ∖ k}(c σ)`. -/
theorem cechDiff_cechRetractionHomotopy_of_eq (R : CechRestrictionRetraction P U Z k) {q : ℕ}
    (c : CechCochain P U Z (q + 1)) (σ : Fin (q + 2) ↪o ι) (p : Fin (q + 2)) (hp : σ p = k) :
    cechDiff P U Z q (cechRetractionHomotopy R q c) σ =
      presheafRes P (cechOpen_le_face U Z σ p)
        (R.retr (cechFace σ p) (not_mem_range_cechFace_of_eq hp)
          (presheafRes P (congrArg (cechOpen U Z) (eq_cechInsert_cechFace_of_eq hp)).ge
            (c σ))) := by
  rw [cechDiff_apply, Fin.sum_univ_succAbove _ p]
  have hzero : ∀ j : Fin (q + 1), cechRetractionHomotopy R q c (cechFace σ (p.succAbove j)) = 0 := by
    intro j
    refine cechRetractionHomotopy_apply_of_mem R c _ ?_
    rw [range_cechFace, ← hp]
    exact ⟨⟨p, rfl⟩, fun h => Fin.succAbove_ne p j (σ.injective h).symm⟩
  simp only [hzero, map_zero, smul_zero, Finset.sum_const_zero, add_zero]
  have hc' : c (cechInsert k (cechFace σ p) (not_mem_range_cechFace_of_eq hp)) =
      presheafRes P (congrArg (cechOpen U Z) (eq_cechInsert_cechFace_of_eq hp)).ge (c σ) := by
    rw [← presheafRes_refl P (c _)]
    exact presheafRes_cochain_congr P c (eq_cechInsert_cechFace_of_eq hp).symm _ _
  rw [cechRetractionHomotopy_apply_of_not_mem R c _ (not_mem_range_cechFace_of_eq hp),
    cechPos_cechFace_of_eq hp, hc', map_zsmul, smul_smul, ← pow_add,
    Even.neg_one_pow ⟨_, rfl⟩, one_smul]

/-- One step: the cochain `c - δ(H c)`, which differs from `c` by a coboundary and has the same
differential as `c` for every cochain `c`. When `c` is a cocycle, so is the step, and it vanishes
on the tuples not containing `k` (`cechRetractionStep_apply_of_not_mem`). -/
def cechRetractionStep (R : CechRestrictionRetraction P U Z k) (q : ℕ) :
    CechCochain P U Z (q + 1) →+ CechCochain P U Z (q + 1) :=
  AddMonoidHom.id _ - (cechDiff P U Z q).comp (cechRetractionHomotopy R q)

theorem cechRetractionStep_apply (R : CechRestrictionRetraction P U Z k) {q : ℕ}
    (c : CechCochain P U Z (q + 1)) :
    cechRetractionStep R q c = c - cechDiff P U Z q (cechRetractionHomotopy R q c) :=
  rfl

theorem cechDiff_cechRetractionStep (R : CechRestrictionRetraction P U Z k) {q : ℕ}
    (c : CechCochain P U Z (q + 1)) :
    cechDiff P U Z (q + 1) (cechRetractionStep R q c) = cechDiff P U Z (q + 1) c := by
  rw [cechRetractionStep_apply, map_sub, cechDiff_cechDiff, sub_zero]

theorem cechRetractionStep_apply_of_not_mem (R : CechRestrictionRetraction P U Z k) {q : ℕ}
    (c : CechCochain P U Z (q + 1)) (hc : cechDiff P U Z (q + 1) c = 0) (σ : Fin (q + 2) ↪o ι)
    (hk : k ∉ Set.range σ) : cechRetractionStep R q c σ = 0 := by
  rw [cechRetractionStep_apply, Pi.sub_apply,
    cechDiff_cechRetractionHomotopy_of_not_mem R c hc σ hk, sub_self]

theorem cechRetractionStep_apply_of_eq (R : CechRestrictionRetraction P U Z k) {q : ℕ}
    (c : CechCochain P U Z (q + 1)) (σ : Fin (q + 2) ↪o ι) (p : Fin (q + 2)) (hp : σ p = k) :
    cechRetractionStep R q c σ = c σ -
      presheafRes P (cechOpen_le_face U Z σ p)
        (R.retr (cechFace σ p) (not_mem_range_cechFace_of_eq hp)
          (presheafRes P (congrArg (cechOpen U Z) (eq_cechInsert_cechFace_of_eq hp)).ge
            (c σ))) := by
  rw [cechRetractionStep_apply, Pi.sub_apply, cechDiff_cechRetractionHomotopy_of_eq R c σ p hp]

theorem cechRetractionStep_apply_eq_zero (R : CechRestrictionRetraction P U Z k) {q : ℕ}
    (c : CechCochain P U Z (q + 1)) (hc : cechDiff P U Z (q + 1) c = 0) (σ : Fin (q + 2) ↪o ι)
    (hσ : c σ = 0) : cechRetractionStep R q c σ = 0 := by
  by_cases hk : k ∈ Set.range σ
  · obtain ⟨p, hp⟩ := hk
    rw [cechRetractionStep_apply_of_eq R c σ p hp, hσ]
    simp
  · exact cechRetractionStep_apply_of_not_mem R c hc σ hk

section Iterate

variable {n : ℕ} {U : Fin (n + 1) → Opens X}

/-- The steps for the indices `0, …, min m (n + 1) - 1`, applied in this order: the steps stop
at the last index `n` when `m > n + 1`. -/
def cechRetractionIter (R : ∀ k, CechRestrictionRetraction P U Z k) (q : ℕ) :
    ℕ → CechCochain P U Z (q + 1) → CechCochain P U Z (q + 1)
  | 0, c => c
  | m + 1, c => if h : m < n + 1 then cechRetractionStep (R ⟨m, h⟩) q (cechRetractionIter R q m c)
      else cechRetractionIter R q m c

theorem cechRetractionIter_succ_of_lt (R : ∀ k, CechRestrictionRetraction P U Z k) {q m : ℕ}
    (h : m < n + 1) (c : CechCochain P U Z (q + 1)) :
    cechRetractionIter R q (m + 1) c = cechRetractionStep (R ⟨m, h⟩) q (cechRetractionIter R q m c) := by
  simp [cechRetractionIter, h]

theorem cechRetractionIter_succ_of_le (R : ∀ k, CechRestrictionRetraction P U Z k) {q m : ℕ}
    (h : n + 1 ≤ m) (c : CechCochain P U Z (q + 1)) :
    cechRetractionIter R q (m + 1) c = cechRetractionIter R q m c := by
  simp [cechRetractionIter, not_lt.2 h]

theorem cechDiff_cechRetractionIter (R : ∀ k, CechRestrictionRetraction P U Z k) {q : ℕ}
    (c : CechCochain P U Z (q + 1)) (m : ℕ) :
    cechDiff P U Z (q + 1) (cechRetractionIter R q m c) = cechDiff P U Z (q + 1) c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < n + 1
    · rw [cechRetractionIter_succ_of_lt R h, cechDiff_cechRetractionStep, ih]
    · rw [cechRetractionIter_succ_of_le R (not_lt.1 h), ih]

/-- For every cochain `c`, the iterate differs from `c` by a coboundary. -/
theorem exists_cechDiff_eq_sub_cechRetractionIter (R : ∀ k, CechRestrictionRetraction P U Z k)
    {q : ℕ} (c : CechCochain P U Z (q + 1)) (m : ℕ) :
    ∃ e : CechCochain P U Z q, cechDiff P U Z q e = c - cechRetractionIter R q m c := by
  induction m with
  | zero => exact ⟨0, by rw [map_zero]; exact (sub_self c).symm⟩
  | succ m ih =>
    obtain ⟨e, he⟩ := ih
    by_cases h : m < n + 1
    · refine ⟨e + cechRetractionHomotopy (R ⟨m, h⟩) q (cechRetractionIter R q m c), ?_⟩
      rw [map_add, he, cechRetractionIter_succ_of_lt R h, cechRetractionStep_apply,
        sub_sub_eq_add_sub, add_sub_right_comm]
    · exact ⟨e, by rw [cechRetractionIter_succ_of_le R (not_lt.1 h), he]⟩

/-- For a cocycle `c`, the iterate vanishes on the tuples missing one of the indices
`0, …, m - 1` (indices are at most `n`, so for `m > n + 1` this is the condition for `m = n + 1`). -/
theorem cechRetractionIter_apply_eq_zero (R : ∀ k, CechRestrictionRetraction P U Z k) {q : ℕ}
    (c : CechCochain P U Z (q + 1)) (hc : cechDiff P U Z (q + 1) c = 0) (m : ℕ)
    (σ : Fin (q + 2) ↪o Fin (n + 1)) (hσ : ∃ k : Fin (n + 1), (k : ℕ) < m ∧ k ∉ Set.range σ) :
    cechRetractionIter R q m c σ = 0 := by
  induction m with
  | zero =>
    obtain ⟨k, hk, -⟩ := hσ
    exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    have hc' := (cechDiff_cechRetractionIter R c m).trans hc
    by_cases h : m < n + 1
    · rw [cechRetractionIter_succ_of_lt R h]
      by_cases hm : (⟨m, h⟩ : Fin (n + 1)) ∈ Set.range σ
      · refine cechRetractionStep_apply_eq_zero _ _ hc' σ (ih ?_)
        obtain ⟨k, hk, hkσ⟩ := hσ
        refine ⟨k, ?_, hkσ⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · exact hk
        · exfalso
          apply hkσ
          have hk' : k = ⟨m, h⟩ := Fin.ext hk
          rw [hk']
          exact hm
      · exact cechRetractionStep_apply_of_not_mem _ _ hc' σ hm
    · rw [cechRetractionIter_succ_of_le R (not_lt.1 h)]
      refine ih ?_
      obtain ⟨k, -, hkσ⟩ := hσ
      exact ⟨k, lt_of_lt_of_le k.isLt (not_lt.1 h), hkσ⟩

/-- Every cocycle of positive degree `q + 1` with `q + 2 < n + 1` (strictly below the top degree
`n` of the cover by `n + 1` opens) is a coboundary. -/
theorem exists_cechDiff_eq_of_lt (R : ∀ k, CechRestrictionRetraction P U Z k) {q : ℕ}
    (hq : q + 2 < n + 1) (c : CechCochain P U Z (q + 1)) (hc : cechDiff P U Z (q + 1) c = 0) :
    ∃ e : CechCochain P U Z q, cechDiff P U Z q e = c := by
  obtain ⟨e, he⟩ := exists_cechDiff_eq_sub_cechRetractionIter R c (n + 1)
  refine ⟨e, ?_⟩
  have h0 : cechRetractionIter R q (n + 1) c = 0 := by
    funext σ
    refine cechRetractionIter_apply_eq_zero R c hc (n + 1) σ ?_
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    have hsurj : Function.Surjective σ := fun k => hall k k.isLt
    have := Fintype.card_le_of_surjective σ hsurj
    simp only [Fintype.card_fin] at this
    omega
  rw [he, h0, sub_zero]

end Iterate

end Langlands.Cohomology.ArtinComparison
