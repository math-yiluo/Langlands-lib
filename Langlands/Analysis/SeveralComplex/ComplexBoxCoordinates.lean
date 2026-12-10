import Langlands.Analysis.SeveralComplex.RectangleMatrixSplitting

/-! # Rectangular coordinates for a cut in a complex box -/

open Complex Set

noncomputable section

namespace Langlands.Analysis.SeveralComplex

/-- Real and imaginary coordinates of a finite family of complex numbers. -/
def complexRealCoordinates (ι : Type) : (ι → ℂ) ≃ₜ ((ι ⊕ ι) → ℝ) where
  toFun z := Sum.elim (fun i => (z i).re) (fun i => (z i).im)
  invFun x i := equivRealProdCLM.symm (x (.inl i), x (.inr i))
  left_inv z := by funext i; exact equivRealProdCLM.symm_apply_apply (z i)
  right_inv x := by funext i; cases i <;> rfl
  continuous_toFun := continuous_pi fun
    | .inl i => continuous_re.comp (continuous_apply i)
    | .inr i => continuous_im.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i =>
    equivRealProdCLM.symm.continuous.comp ((continuous_apply _).prodMk (continuous_apply _))

@[simp] theorem complexRealCoordinates_inl {ι : Type} (z : ι → ℂ) (i : ι) :
    complexRealCoordinates ι z (.inl i) = (z i).re := rfl

@[simp] theorem complexRealCoordinates_inr {ι : Type} (z : ι → ℂ) (i : ι) :
    complexRealCoordinates ι z (.inr i) = (z i).im := rfl

/-- Replace the bounds on one real or imaginary coordinate of a closed box. -/
def complexBoxSlice {ι : Type} [DecidableEq ι] (a b : (ι ⊕ ι) → ℝ)
    (i : ι ⊕ ι) (l r : ℝ) : Set (ι → ℂ) :=
  complexRealCoordinates ι ⁻¹' Icc (Function.update a i l) (Function.update b i r)

private def separateCoordinate {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    (ι → ℂ) ≃L[ℂ] (({j // j ≠ i} → ℂ) × ℂ) :=
  (((LinearEquiv.piCongrLeft ℂ (fun _ : ι => ℂ) (Equiv.optionSubtypeNe i)).symm.trans
    (LinearEquiv.piOptionEquivProd (M := fun _ => ℂ) ℂ)).trans
    (LinearEquiv.prodComm ℂ ℂ _)).toContinuousLinearEquiv

private theorem separateCoordinate_fst {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    (z : ι → ℂ) (j : {j // j ≠ i}) : (separateCoordinate i z).1 j = z j := rfl

private theorem separateCoordinate_snd {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    (z : ι → ℂ) : (separateCoordinate i z).2 = z i := rfl

private theorem mem_updated_Icc_iff {ι : Type} [DecidableEq ι] {a b x : ι → ℝ}
    {i : ι} {l r : ℝ} :
    x ∈ Icc (Function.update a i l) (Function.update b i r) ↔
      x i ∈ Icc l r ∧ ∀ j ≠ i, x j ∈ Icc (a j) (b j) := by
  constructor
  · intro hx
    exact ⟨by simpa using And.intro (hx.1 i) (hx.2 i), fun j hj => by
      simpa only [Function.update_of_ne hj, mem_Icc] using And.intro (hx.1 j) (hx.2 j)⟩
  · intro ⟨hi, hrest⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_cases hj : j = i
      · subst j
        simpa using hi.1
      · simpa only [Function.update_of_ne hj] using (hrest j hj).1
    · by_cases hj : j = i
      · subst j
        simpa using hi.2
      · simpa only [Function.update_of_ne hj] using (hrest j hj).2

private def remainingBox {ι : Type} (i : ι) (a b : (ι ⊕ ι) → ℝ) :
    Set ({j // j ≠ i} → ℂ) :=
  complexRealCoordinates _ ⁻¹'
    Icc (a ∘ Sum.map Subtype.val Subtype.val) (b ∘ Sum.map Subtype.val Subtype.val)

private theorem isCompact_remainingBox {ι : Type} [Fintype ι] (i : ι) (a b : (ι ⊕ ι) → ℝ) :
    IsCompact (remainingBox i a b) :=
  (complexRealCoordinates _).isCompact_preimage.mpr isCompact_Icc

private theorem mem_remainingBox_iff {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    {a b : (ι ⊕ ι) → ℝ} (z : ι → ℂ) :
    (separateCoordinate i z).1 ∈ remainingBox i a b ↔
      ∀ j ≠ i, (z j).re ∈ Icc (a (.inl j)) (b (.inl j)) ∧
        (z j).im ∈ Icc (a (.inr j)) (b (.inr j)) := by
  constructor
  · intro h j hj
    exact ⟨by simpa [separateCoordinate_fst] using
      And.intro (h.1 (.inl ⟨j, hj⟩)) (h.2 (.inl ⟨j, hj⟩)), by
      simpa [separateCoordinate_fst] using And.intro (h.1 (.inr ⟨j, hj⟩)) (h.2 (.inr ⟨j, hj⟩))⟩
  · intro h
    refine ⟨fun k => ?_, fun k => ?_⟩
    · cases k with
      | inl k => simpa [separateCoordinate_fst] using (h k k.property).1.1
      | inr k => simpa [separateCoordinate_fst] using (h k k.property).2.1
    · cases k with
      | inl k => simpa [separateCoordinate_fst] using (h k k.property).1.2
      | inr k => simpa [separateCoordinate_fst] using (h k k.property).2.2

/-- An arbitrary real or imaginary coordinate of a box can be separated as
the real part of one complex coordinate. Bounds in the remaining
coordinates give a compact parameter set and a fixed imaginary interval. -/
theorem exists_complexBox_rectangle_coordinates
    {ι : Type} [Fintype ι] [DecidableEq ι] {a b : (ι ⊕ ι) → ℝ} (hab : a ≤ b) (i : ι ⊕ ι) :
    ∃ (e : (ι → ℂ) ≃L[ℂ] (({j // j ≠ i.elim id id} → ℂ) × ℂ))
      (K : Set ({j // j ≠ i.elim id id} → ℂ)) (c d : ℝ),
      IsCompact K ∧ c ≤ d ∧ ∀ l r : ℝ,
        complexBoxSlice a b i l r = e ⁻¹' (K ×ˢ (Icc l r ×ℂ Icc c d)) := by
  cases i with
  | inl i =>
    refine ⟨separateCoordinate i, remainingBox i a b, a (.inr i), b (.inr i),
      isCompact_remainingBox i a b, hab (.inr i), fun l r => ?_⟩
    ext z
    change complexRealCoordinates ι z ∈ Icc _ _ ↔
      (separateCoordinate i z).1 ∈ remainingBox i a b ∧
      (separateCoordinate i z).2.re ∈ Icc l r ∧ (separateCoordinate i z).2.im ∈ Icc _ _
    rw [mem_updated_Icc_iff, separateCoordinate_snd, mem_remainingBox_iff]
    constructor
    · rintro ⟨hcut, hrest⟩
      exact ⟨fun k hk => ⟨hrest (.inl k) (by simpa using hk), hrest (.inr k) (by simp)⟩,
        hcut, hrest (.inr i) (by simp)⟩
    · rintro ⟨hk, hcut, him⟩
      refine ⟨hcut, fun k hkne => ?_⟩
      cases k with
      | inl k => exact (hk k (fun h => hkne (congrArg Sum.inl h))).1
      | inr k =>
        by_cases h : k = i
        · subst k
          exact him
        · exact (hk k h).2
  | inr i =>
    let rot := (LinearEquiv.smulOfNeZero ℂ ℂ (-I) (neg_ne_zero.mpr I_ne_zero)).toContinuousLinearEquiv
    let e := (separateCoordinate i).trans ((ContinuousLinearEquiv.refl ℂ _).prodCongr rot)
    refine ⟨e, remainingBox i a b, -b (.inl i), -a (.inl i),
      isCompact_remainingBox i a b, neg_le_neg (hab (.inl i)), fun l r => ?_⟩
    have hfst (z : ι → ℂ) : (e z).1 = (separateCoordinate i z).1 := rfl
    have hsnd (z : ι → ℂ) : (e z).2 = (-I) * z i := rfl
    ext z
    change complexRealCoordinates ι z ∈ Icc _ _ ↔
      (e z).1 ∈ remainingBox i a b ∧ (e z).2.re ∈ Icc l r ∧ (e z).2.im ∈ Icc _ _
    rw [mem_updated_Icc_iff, hfst, hsnd, mem_remainingBox_iff]
    simp only [complexRealCoordinates_inr, neg_mul, neg_re, I_mul_re, neg_neg, neg_im, I_mul_im,
      mem_Icc, neg_le_neg_iff]
    constructor
    · rintro ⟨hcut, hrest⟩
      exact ⟨fun k hk => ⟨hrest (.inl k) (by simp), hrest (.inr k) (by simpa using hk)⟩, hcut,
        (hrest (.inl i) (by simp)).2, (hrest (.inl i) (by simp)).1⟩
    · rintro ⟨hk, hcut, him⟩
      refine ⟨hcut, fun k hkne => ?_⟩
      cases k with
      | inl k =>
        by_cases h : k = i
        · subst k
          exact ⟨him.2, him.1⟩
        · exact (hk k h).1
      | inr k => exact (hk k (fun h => hkne (congrArg Sum.inr h))).2

private theorem rectangleFace_subset_preimage
    {ι : Type} [Fintype ι] [DecidableEq ι] {a b : (ι ⊕ ι) → ℝ} {i : ι ⊕ ι}
    {s c d : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Set E}
    {e : (ι → ℂ) ≃L[ℂ] (E × ℂ)} {O : Set (ι → ℂ)}
    (he : complexBoxSlice a b i s s = e ⁻¹' (K ×ˢ (Icc s s ×ℂ Icc c d)))
    (hface : complexBoxSlice a b i s s ⊆ O) :
    K ×ˢ ({s} ×ℂ Icc c d) ⊆ e.symm ⁻¹' O := by
  intro p hp
  apply hface
  rw [he, mem_preimage, e.apply_symm_apply, Icc_self]
  exact hp

/-- Analytic additive splitting near adjacent closed slices of a complex box. -/
theorem exists_cauchy_split_near_complexBox_face
    {ι : Type} [Fintype ι] [DecidableEq ι] {a b : (ι ⊕ ι) → ℝ} (hab : a ≤ b) (i : ι ⊕ ι)
    {l s r : ℝ} {O : Set (ι → ℂ)} (hO : IsOpen O)
    (hface : complexBoxSlice a b i s s ⊆ O)
    {f : (ι → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f O) :
    ∃ L R : Set (ι → ℂ), IsOpen L ∧ IsOpen R ∧
      complexBoxSlice a b i l s ⊆ L ∧ complexBoxSlice a b i s r ⊆ R ∧
      L ∩ R ⊆ O ∧ ∃ g₁ g₂ : (ι → ℂ) → ℂ,
      AnalyticOnNhd ℂ g₁ L ∧ AnalyticOnNhd ℂ g₂ R ∧ EqOn f (g₁ - g₂) (L ∩ R) := by
  obtain ⟨e, K, c, d, hK, hcd, he⟩ := exists_complexBox_rectangle_coordinates hab i
  obtain ⟨L, R, hL, hR, hKL, hKR, hLR, g₁, g₂, hg₁, hg₂, heq⟩ :=
    exists_cauchy_split_near_rectangle_face hK hcd (hO.preimage e.symm.continuous)
      (rectangleFace_subset_preimage (he s s) hface)
      (f := fun p => f (e.symm p))
      (fun p hp => (hf _ hp).comp (e.symm.toContinuousLinearMap.analyticAt p))
  refine ⟨e ⁻¹' L, e ⁻¹' R, hL.preimage e.continuous, hR.preimage e.continuous,
    ?_, ?_, ?_, fun p => g₁ (e p), fun p => g₂ (e p),
    fun p hp => (hg₁ _ hp).comp (e.toContinuousLinearMap.analyticAt p),
    fun p hp => (hg₂ _ hp).comp (e.toContinuousLinearMap.analyticAt p), ?_⟩
  · rw [he l s]
    exact fun p hp => hKL ⟨hp.1, hp.2.1.2, hp.2.2⟩
  · rw [he s r]
    exact fun p hp => hKR ⟨hp.1, hp.2.1.1, hp.2.2⟩
  · intro p hp
    simpa only [mem_preimage, e.symm_apply_apply] using hLR (show e p ∈ L ∩ R from hp)
  · intro p hp
    simpa only [e.symm_apply_apply, Pi.sub_apply] using heq (show e p ∈ L ∩ R from hp)

/-- Finitely many scalar functions split additively on the same pair of
neighborhoods of the slices. -/
theorem exists_cauchy_split_family_near_complexBox_face
    {ι : Type} [Fintype ι] [DecidableEq ι] {a b : (ι ⊕ ι) → ℝ} (hab : a ≤ b) (i : ι ⊕ ι)
    {l t r : ℝ} {O : Set (ι → ℂ)} (hO : IsOpen O)
    (hface : complexBoxSlice a b i t t ⊆ O)
    {m : Type} [Fintype m] {f : m → (ι → ℂ) → ℂ} (hf : ∀ j, AnalyticOnNhd ℂ (f j) O) :
    ∃ L T : Set (ι → ℂ), IsOpen L ∧ IsOpen T ∧
      complexBoxSlice a b i l t ⊆ L ∧ complexBoxSlice a b i t r ⊆ T ∧ L ∩ T ⊆ O ∧
      ∃ g₁ g₂ : m → (ι → ℂ) → ℂ,
        (∀ j, AnalyticOnNhd ℂ (g₁ j) L) ∧ (∀ j, AnalyticOnNhd ℂ (g₂ j) T) ∧
        ∀ j, EqOn (f j) (g₁ j - g₂ j) (L ∩ T) := by
  let F : Option m → (ι → ℂ) → ℂ := fun j => j.elim 0 f
  have hF (j : Option m) : AnalyticOnNhd ℂ (F j) O := by
    cases j with
    | none => exact analyticOnNhd_const
    | some j => exact hf j
  choose L T hL hT hKL hKT hLT g₁ g₂ hg₁ hg₂ heq using fun j =>
    exists_cauchy_split_near_complexBox_face hab i hO hface (l := l) (r := r) (hF j)
  refine ⟨⋂ j, L j, ⋂ j, T j, isOpen_iInter_of_finite hL, isOpen_iInter_of_finite hT,
    fun p hp => mem_iInter.mpr (fun j => hKL j hp),
    fun p hp => mem_iInter.mpr (fun j => hKT j hp), ?_,
    g₁ ∘ some, g₂ ∘ some, ?_, ?_, ?_⟩
  · intro p hp
    exact hLT none ⟨mem_iInter.mp hp.1 none, mem_iInter.mp hp.2 none⟩
  · exact fun j => (hg₁ (some j)).mono (iInter_subset L (some j))
  · exact fun j => (hg₂ (some j)).mono (iInter_subset T (some j))
  · exact fun j p hp => heq (some j) ⟨mem_iInter.mp hp.1 _, mem_iInter.mp hp.2 _⟩

/-- Analytic splitting of an off-diagonal block transition near adjacent
closed slices of a complex box. -/
theorem exists_block_matrix_split_near_complexBox_face
    {ι : Type} [Fintype ι] [DecidableEq ι] {a b : (ι ⊕ ι) → ℝ} (hab : a ≤ b) (i : ι ⊕ ι)
    {l s r : ℝ} {O : Set (ι → ℂ)} (hO : IsOpen O)
    (hface : complexBoxSlice a b i s s ⊆ O)
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : (ι → ℂ) → Matrix m n ℂ} {B : (ι → ℂ) → Matrix n m ℂ}
    (hA : ∀ j k, AnalyticOnNhd ℂ (fun p => A p j k) O)
    (hB : ∀ j k, AnalyticOnNhd ℂ (fun p => B p j k) O) :
    ∃ L R : Set (ι → ℂ), IsOpen L ∧ IsOpen R ∧
      complexBoxSlice a b i l s ⊆ L ∧ complexBoxSlice a b i s r ⊆ R ∧
      L ∩ R ⊆ O ∧ ∃ P Q : (ι → ℂ) → Matrix (m ⊕ n) (m ⊕ n) ℂ,
      (∀ j k, AnalyticOnNhd ℂ (fun p => P p j k) L) ∧
      (∀ j k, AnalyticOnNhd ℂ (fun p => Q p j k) R) ∧
      (∀ p ∈ L, IsUnit (P p)) ∧ (∀ p ∈ R, IsUnit (Q p)) ∧
      ∀ p ∈ L ∩ R,
        (Matrix.fromBlocks 1 (A p) 0 1 * Matrix.fromBlocks 1 0 (-B p) 1) * Q p = P p := by
  obtain ⟨e, K, c, d, hK, hcd, he⟩ := exists_complexBox_rectangle_coordinates hab i
  obtain ⟨L, R, hL, hR, hKL, hKR, hLR, P, Q, hP, hQ, hPu, hQu, heq⟩ :=
    exists_block_matrix_split_near_rectangle_face hK hcd (hO.preimage e.symm.continuous)
      (rectangleFace_subset_preimage (he s s) hface) (A := fun p => A (e.symm p))
      (B := fun p => B (e.symm p))
      (fun j k p hp => (hA j k _ hp).comp (e.symm.toContinuousLinearMap.analyticAt p))
      (fun j k p hp => (hB j k _ hp).comp (e.symm.toContinuousLinearMap.analyticAt p))
  refine ⟨e ⁻¹' L, e ⁻¹' R, hL.preimage e.continuous, hR.preimage e.continuous,
    ?_, ?_, ?_, fun p => P (e p), fun p => Q (e p),
    fun j k p hp => (hP j k _ hp).comp (e.toContinuousLinearMap.analyticAt p),
    fun j k p hp => (hQ j k _ hp).comp (e.toContinuousLinearMap.analyticAt p),
    fun p hp => hPu _ hp, fun p hp => hQu _ hp, ?_⟩
  · rw [he l s]
    exact fun p hp => hKL ⟨hp.1, hp.2.1.2, hp.2.2⟩
  · rw [he s r]
    exact fun p hp => hKR ⟨hp.1, hp.2.1.1, hp.2.2⟩
  · intro p hp
    simpa only [mem_preimage, e.symm_apply_apply] using hLR (show e p ∈ L ∩ R from hp)
  · intro p hp
    simpa only [e.symm_apply_apply] using heq _ (show e p ∈ L ∩ R from hp)

end Langlands.Analysis.SeveralComplex
