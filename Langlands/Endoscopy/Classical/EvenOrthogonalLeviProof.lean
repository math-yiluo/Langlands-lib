import Langlands.Endoscopy.Classical.EvenOrthogonalLeviStatement
import Langlands.Endoscopy.Classical.SplitBCLeviProof
import Langlands.Endoscopy.Classical.EvenOrthogonalBlockLevi
import Langlands.Endoscopy.Classical.EvenOrthogonalWingLeviProof

/-! # Proof of the comparison and the Levi products for quasi-split `SO_{2m+2}` -/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open GeneralLinear SelfDualBlocks GenericIntertwining
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField

universe u

namespace Comparison

variable {m : ℕ}

/-! ### Coordinates -/

theorem coord_val (i : Index m) : (coord m i : ℕ) = position m i := rfl

theorem coord_injective (m : ℕ) : Function.Injective (coord m) := by
  intro i j h
  have h' := congrArg Fin.val h
  simp only [coord_val] at h'
  rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
    simp [position, Fin.ext_iff] at h' ⊢ <;> omega

/-- The coordinates `coord m` as an equivalence. -/
def coordEquiv (m : ℕ) : Index m ≃ Coord m :=
  Equiv.ofBijective (coord m) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨coord_injective m, by simp [SplitBC.size]; ring⟩)

theorem coordEquiv_apply (i : Index m) : coordEquiv m i = coord m i := rfl

theorem coordEquiv_symm_coord (i : Index m) : (coordEquiv m).symm (coord m i) = i :=
  (coordEquiv m).symm_apply_apply i

theorem coord_inl_none : coord m (.inl none) = mid m := rfl

theorem coord_inr_none : coord m (.inr none) = mid' m := rfl

theorem coord_inl_ne_mid (i : Fin m) : coord m (.inl (some i)) ≠ mid m := by
  intro h
  have := congrArg Fin.val h
  simp [coord_val, position, val_mid] at this
  omega

theorem coord_inl_ne_mid' (i : Fin m) : coord m (.inl (some i)) ≠ mid' m := by
  intro h
  have := congrArg Fin.val h
  simp [coord_val, position, val_mid'] at this
  omega

theorem coord_inr_ne_mid (i : Fin m) : coord m (.inr (some i)) ≠ mid m := by
  intro h
  have := congrArg Fin.val h
  simp [coord_val, position, val_mid] at this
  omega

theorem coord_inr_ne_mid' (i : Fin m) : coord m (.inr (some i)) ≠ mid' m := by
  intro h
  have := congrArg Fin.val h
  simp [coord_val, position, val_mid'] at this
  omega

theorem pairPerm_coord_inl (i : Fin m) :
    pairPerm m (coord m (.inl (some i))) = coord m (.inr (some i)) := by
  rw [pairPerm_of_ne (coord_inl_ne_mid i) (coord_inl_ne_mid' i)]
  apply Fin.ext
  rw [Fin.val_rev, coord_val, coord_val]
  simp only [position, SplitBC.size]
  omega

theorem pairPerm_coord_inr (i : Fin m) :
    pairPerm m (coord m (.inr (some i))) = coord m (.inl (some i)) := by
  rw [pairPerm_of_ne (coord_inr_ne_mid i) (coord_inr_ne_mid' i)]
  apply Fin.ext
  rw [Fin.val_rev, coord_val, coord_val]
  simp only [position, SplitBC.size]
  omega

/-! ### The Gram matrix -/

variable {F : Type u} [Field F] [NeZero (2 : F)] {d : Fˣ}

theorem gramUnit_coord (i j : Index m) :
    (gramUnit m d : Matrix (Coord m) (Coord m) F) (coord m i) (coord m j) = gram m d i j := by
  rw [gramUnit, monomial_apply]
  change _ = pairing m d _ _
  rcases j with (_ | j) | (_ | j)
  · rw [coord_inl_none, pairPerm_mid, ← coord_inl_none]
    simp only [(coord_injective m).eq_iff]
    rcases i with (_ | i) | (_ | i) <;>
      simp [pairing, Pi.single_apply, gramCoeff, coord_inl_none]
  · rw [pairPerm_coord_inl]
    simp only [(coord_injective m).eq_iff]
    rcases i with (_ | i) | (_ | i) <;>
      simp [pairing, Pi.single_apply, gramCoeff, coord_inl_ne_mid, coord_inl_ne_mid', eq_comm]
  · rw [coord_inr_none, pairPerm_mid', ← coord_inr_none]
    simp only [(coord_injective m).eq_iff]
    rcases i with (_ | i) | (_ | i) <;>
      simp [pairing, Pi.single_apply, gramCoeff, coord_inr_none, (mid_ne_mid' m).symm]
  · rw [pairPerm_coord_inr]
    simp only [(coord_injective m).eq_iff]
    rcases i with (_ | i) | (_ | i) <;>
      simp [pairing, Pi.single_apply, gramCoeff, coord_inr_ne_mid, coord_inr_ne_mid', eq_comm]

theorem gramUnit_eq :
    (gramUnit m d : Matrix (Coord m) (Coord m) F) =
      Matrix.reindex (coordEquiv m) (coordEquiv m) (gram m d) := by
  ext x y
  obtain ⟨i, rfl⟩ := (coordEquiv m).surjective x
  obtain ⟨j, rfl⟩ := (coordEquiv m).surjective y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  exact gramUnit_coord i j

/-! ### Isometries as matrices -/

omit [NeZero (2 : F)] in
theorem sum_single (v : Space m F) : (∑ i, v i • (Pi.single i 1 : Space m F)) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

omit [NeZero (2 : F)] in
theorem gram_eval (v w : Space m F) : v ⬝ᵥ gram m d *ᵥ w = form m d v w := by
  conv_rhs => rw [← sum_single v, ← sum_single w]
  rw [Matrix.dotProduct_mulVec]
  simp only [dotProduct, Matrix.vecMul, gram, Matrix.of_apply,
    EpsilonHermitianForm.map_sum_left, EpsilonHermitianForm.map_smul_left,
    EpsilonHermitianForm.map_sum_right, EpsilonHermitianForm.map_smul_right]
  rfl

omit [NeZero (2 : F)] in
theorem pull_eval (B G : Matrix (Index m) (Index m) F) (v w : Space m F) :
    v ⬝ᵥ (Bᵀ * G * B) *ᵥ w = (B *ᵥ v) ⬝ᵥ G *ᵥ (B *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

omit [NeZero (2 : F)] in
theorem eval_single (B : Matrix (Index m) (Index m) F) (i j : Index m) :
    Pi.single i 1 ⬝ᵥ B *ᵥ Pi.single j 1 = B i j := by
  simp

omit [NeZero (2 : F)] in
theorem gram_preserved (g : full m d) : (matrix g)ᵀ * gram m d * matrix g = gram m d := by
  ext i j
  rw [← eval_single ((matrix g)ᵀ * gram m d * matrix g), ← eval_single (gram m d),
    pull_eval, gram_eval, gram_eval, matrix, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec]
  exact g.property _ _

omit [NeZero (2 : F)] in
theorem realize {B : Matrix (Index m) (Index m) F} (hu : IsUnit B)
    (h : Bᵀ * gram m d * B = gram m d) : ∃ g : full m d, matrix g = B := by
  let e := B.toLinearEquiv' hu.invertible
  have he : e ∈ full m d := by
    intro x y
    change form m d (B *ᵥ x) (B *ᵥ y) = form m d x y
    rw [← gram_eval, ← gram_eval, ← pull_eval, h]
  exact ⟨⟨e, he⟩, Matrix.toLin'.symm_apply_apply B⟩

variable (m d) in
/-- The matrices of the isometries of the rational model in the coordinates `coord m`. -/
def rep : full m d →* GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  (Units.map (Matrix.reindexAlgEquiv F F (coordEquiv m)).toRingEquiv.toMonoidHom).comp
    ((Units.map (LinearMap.toMatrixAlgEquiv' (R := F) (n := Index m)).toRingEquiv.toMonoidHom).comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv F (Space m F)).symm.toMonoidHom.comp
        (full m d).subtype))

omit [NeZero (2 : F)] in
theorem coe_rep (g : full m d) :
    (rep m d g : Matrix (Coord m) (Coord m) F) =
      Matrix.reindex (coordEquiv m) (coordEquiv m) (matrix g) := rfl

omit [NeZero (2 : F)] in
theorem rep_apply (g : full m d) (i j : Index m) :
    (rep m d g : Matrix (Coord m) (Coord m) F) (coord m i) (coord m j) = matrix g i j := by
  rw [coe_rep, Matrix.reindex_apply, Matrix.submatrix_apply, coordEquiv_symm_coord,
    coordEquiv_symm_coord]

omit [NeZero (2 : F)] in
theorem rep_injective : Function.Injective (rep m d (F := F)) := by
  intro g g' h
  have h1 : matrix g = matrix g' := by
    have := congrArg (fun x : GeneralLinear _ F => (x : Matrix (Coord m) (Coord m) F)) h
    simp only [coe_rep] at this
    exact (Matrix.reindex (coordEquiv m) (coordEquiv m)).injective this
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact LinearMap.toMatrix'.injective h1

theorem rep_transpose_mul_mul (g : full m d) :
    (rep m d g : Matrix (Coord m) (Coord m) F)ᵀ * (gramUnit m d : Matrix (Coord m) (Coord m) F) *
        (rep m d g : Matrix (Coord m) (Coord m) F) =
      Matrix.reindex (coordEquiv m) (coordEquiv m) ((matrix g)ᵀ * gram m d * matrix g) := by
  rw [coe_rep, gramUnit_eq]
  simp only [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]

omit [NeZero (2 : F)] in
theorem det_matrix (g : full m d) : (matrix g).det = (det m d g : F) := by
  rw [matrix, LinearMap.det_toMatrix']
  exact (LinearEquiv.coe_det g.val).symm

omit [NeZero (2 : F)] in
theorem det_rep (g : full m d) :
    (rep m d g : Matrix (Coord m) (Coord m) F).det = (det m d g : F) := by
  rw [coe_rep, Matrix.det_reindex_self, det_matrix]

theorem rep_mem_points (g : special m d) : rep m d g.val ∈ points m d := by
  rw [mem_points_iff, twist_eq_self_iff]
  refine ⟨?_, ?_⟩
  · rw [rep_transpose_mul_mul, gram_preserved, ← gramUnit_eq]
  · rw [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, det_rep,
      MonoidHom.mem_ker.mp g.2, Units.val_one]

theorem exists_rep_eq {x : GeneralLinear (SplitBC.size .sp (m + 1)) F} (hx : x ∈ points m d) :
    ∃ g : special m d, rep m d g.val = x := by
  rw [mem_points_iff, twist_eq_self_iff] at hx
  set B : Matrix (Index m) (Index m) F :=
    Matrix.reindex (coordEquiv m).symm (coordEquiv m).symm (x : Matrix (Coord m) (Coord m) F)
    with hBdef
  have hB : (x : Matrix (Coord m) (Coord m) F) =
      Matrix.reindex (coordEquiv m) (coordEquiv m) B := by
    simp [hBdef]
  have hu : IsUnit B :=
    ⟨Units.map (Matrix.reindexAlgEquiv F F (coordEquiv m).symm).toRingEquiv.toMonoidHom x, rfl⟩
  have hform : Bᵀ * gram m d * B = gram m d := by
    have h := hx.1
    rw [hB, gramUnit_eq] at h
    simp only [Matrix.reindex_apply, Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv] at h
    have := congrArg (fun X : Matrix (Coord m) (Coord m) F =>
      X.submatrix (coordEquiv m) (coordEquiv m)) h
    simpa [Matrix.submatrix_submatrix] using this
  have hdet : B.det = 1 := by
    have h2 := hx.2
    rw [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, hB,
      Matrix.det_reindex_self] at h2
    exact h2
  obtain ⟨g, hg⟩ := realize hu hform
  refine ⟨⟨g, ?_⟩, ?_⟩
  · rw [MonoidHom.mem_ker, Units.ext_iff, ← det_matrix, hg, hdet, Units.val_one]
  · apply Units.ext
    rw [coe_rep, hg, hB]

variable (m d) in
/-- The special orthogonal group of the rational model maps to the matrix model. -/
def specialHom : special m d →* points m d :=
  ((rep m d).comp (special m d).subtype).codRestrict (points m d) fun g => rep_mem_points g

variable (m d) in
/-- The special orthogonal group of the rational model is the matrix model. -/
def specialEquiv : special m d ≃* points m d :=
  MulEquiv.ofBijective (specialHom m d)
    ⟨fun g g' h => Subtype.ext (rep_injective (congrArg Subtype.val h)),
      fun x => by
        obtain ⟨g, hg⟩ := exists_rep_eq x.2
        exact ⟨g, Subtype.ext hg⟩⟩

theorem specialEquiv_apply (g : special m d) :
    ((specialEquiv m d g : points m d) : GeneralLinear (SplitBC.size .sp (m + 1)) F) =
      rep m d g.val := rfl

/-! ### Upper and lower conditions through flags -/

section Flags

variable {F : Type u} [Field F] {b : SplitBC.Family} {n : ℕ} (c : Cuts n)

theorem isUpper_of_reflect {G H : Matrix (SplitBC.Index b n) (SplitBC.Index b n) F}
    {σ : Equiv.Perm (SplitBC.Index b n)}
    (hσ : ∀ y, SplitBC.cutLabel b c (σ y) = -SplitBC.cutLabel b c y)
    {α β : SplitBC.Index b n → F} (hGH : ∀ x y, G x y = α x * H (σ y) (σ x) * β y)
    (hH : IsUpper (SplitBC.cutLabel b c) H) : IsUpper (SplitBC.cutLabel b c) G := by
  intro x y hxy
  rw [hGH, hH (σ y) (σ x) (by rw [hσ, hσ]; omega), mul_zero, zero_mul]

/-- For a pair of matrices exchanged by a label-reversing reflection, the upper condition is
the stabilization of the flags of the cuts. -/
theorem isUpper_iff_flags {G H : Matrix (SplitBC.Index b n) (SplitBC.Index b n) F}
    {σ : Equiv.Perm (SplitBC.Index b n)}
    (hσ : ∀ y, SplitBC.cutLabel b c (σ y) = -SplitBC.cutLabel b c y)
    {α β : SplitBC.Index b n → F} (hGH : ∀ x y, G x y = α x * H (σ y) (σ x) * β y)
    (hHG : ∀ x y, H x y = α x * G (σ y) (σ x) * β y) :
    IsUpper (SplitBC.cutLabel b c) G ↔ ∀ k ∈ c.ends,
      (∀ i j : SplitBC.Index b n, k ≤ i.val → j.val < k → G i j = 0) ∧
        ∀ i j : SplitBC.Index b n, k ≤ i.val → j.val < k → H i j = 0 := by
  constructor
  · intro hG k hk
    have hH := isUpper_of_reflect c hσ hHG hG
    exact ⟨fun i j hi hj => hG i j (SplitBC.LeviBlocks.cutLabel_lt_of_end c hk hi hj),
      fun i j hi hj => hH i j (SplitBC.LeviBlocks.cutLabel_lt_of_end c hk hi hj)⟩
  · intro h x y hxy
    by_cases hy : (y : ℕ) < c.last
    · exact SplitBC.LeviBlocks.apply_eq_zero_of_flags c (fun k hk => (h k hk).1) hy hxy
    · have hy0 := SplitBC.LeviBlocks.cutLabel_nonneg c (not_lt.mp hy)
      have hsx : ((σ x : SplitBC.Index b n) : ℕ) < c.last :=
        SplitBC.lt_last_of_cutLabel_neg (by rw [hσ]; omega)
      rw [hGH, SplitBC.LeviBlocks.apply_eq_zero_of_flags c (fun k hk => (h k hk).2) hsx
        (by rw [hσ, hσ]; omega), mul_zero, zero_mul]

theorem isLower_iff_isUpper_rev (G : Matrix (SplitBC.Index b n) (SplitBC.Index b n) F) :
    IsLower (SplitBC.cutLabel b c) G ↔
      IsUpper (SplitBC.cutLabel b c) (G.submatrix Fin.rev Fin.rev) := by
  constructor
  · intro h x y hxy
    exact h _ _ (by rw [SplitBC.cutLabel_isSelfDual, SplitBC.cutLabel_isSelfDual]; omega)
  · intro h x y hxy
    have := h x.rev y.rev (by rw [SplitBC.cutLabel_isSelfDual, SplitBC.cutLabel_isSelfDual]; omega)
    simpa using this

/-- The lower condition is the stabilization of the opposite flags of the cuts. -/
theorem isLower_iff_flags {G H : Matrix (SplitBC.Index b n) (SplitBC.Index b n) F}
    {σ : Equiv.Perm (SplitBC.Index b n)}
    (hσ : ∀ y, SplitBC.cutLabel b c (σ y) = -SplitBC.cutLabel b c y)
    {α β : SplitBC.Index b n → F} (hGH : ∀ x y, G x y = α x * H (σ y) (σ x) * β y)
    (hHG : ∀ x y, H x y = α x * G (σ y) (σ x) * β y) :
    IsLower (SplitBC.cutLabel b c) G ↔ ∀ k ∈ c.ends,
      (∀ i j : SplitBC.Index b n, k ≤ i.val → j.val < k → G i.rev j.rev = 0) ∧
        ∀ i j : SplitBC.Index b n, k ≤ i.val → j.val < k → H i.rev j.rev = 0 := by
  rw [isLower_iff_isUpper_rev]
  have hσ' : ∀ y, SplitBC.cutLabel b c ((Fin.revPerm.trans (σ.trans Fin.revPerm)) y) =
      -SplitBC.cutLabel b c y := by
    intro y
    simp only [Equiv.trans_apply, Fin.revPerm_apply]
    rw [SplitBC.cutLabel_isSelfDual, hσ, SplitBC.cutLabel_isSelfDual, neg_neg]
  exact isUpper_iff_flags c (H := H.submatrix Fin.rev Fin.rev) hσ'
    (α := fun x => α x.rev) (β := fun y => β y.rev)
    (fun x y => by simp [hGH]) (fun x y => by simp [hHG])

end Flags

/-! ### Flags and opposite flags -/

section Spaces

variable {F : Type u} [Field F] {N : ℕ}

theorem map_eq_iff (E : Submodule F (Fin N → F)) (g : GeneralLinear N F) :
    E.map (Matrix.toLin' g.val) = E ↔
      E.map (Matrix.toLin' g.val) ≤ E ∧ E.map (Matrix.toLin' (g⁻¹).val) ≤ E := by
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

theorem map_map_inv (W : Submodule F (Fin N → F)) (g : GeneralLinear N F) :
    (W.map (Matrix.toLin' (g⁻¹).val)).map (Matrix.toLin' g.val) = W := by
  rw [← Submodule.map_comp, ← Matrix.toLin'_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.toLin'_one, Submodule.map_id]

theorem map_inv_map (W : Submodule F (Fin N → F)) (g : GeneralLinear N F) :
    (W.map (Matrix.toLin' g.val)).map (Matrix.toLin' (g⁻¹).val) = W := by
  rw [← Submodule.map_comp, ← Matrix.toLin'_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.toLin'_one, Submodule.map_id]

theorem map_conj (E : Submodule F (Fin N → F)) (B x : GeneralLinear N F) :
    E.map (Matrix.toLin' (B⁻¹ * x * B).val) =
      ((E.map (Matrix.toLin' B.val)).map (Matrix.toLin' x.val)).map
        (Matrix.toLin' (B⁻¹).val) := by
  rw [Units.val_mul, Units.val_mul, Matrix.toLin'_mul, Matrix.toLin'_mul, Submodule.map_comp,
    Submodule.map_comp]

theorem map_conj_eq_iff (E : Submodule F (Fin N → F)) (B x : GeneralLinear N F) :
    (E.map (Matrix.toLin' B.val)).map (Matrix.toLin' x.val) = E.map (Matrix.toLin' B.val) ↔
      E.map (Matrix.toLin' (B⁻¹ * x * B).val) = E := by
  rw [map_conj]
  constructor
  · intro h
    rw [h, map_inv_map]
  · intro h
    have h' := congrArg (fun W => W.map (Matrix.toLin' B.val)) h
    rwa [map_map_inv] at h'

variable {b : SplitBC.Family} {n : ℕ}

variable (b n F) in
/-- The span of the last `k` coordinate vectors. -/
def oppFlag (k : ℕ) : Submodule F (SplitBC.Index b n → F) :=
  Submodule.span F {v | ∃ i : SplitBC.Index b n, i.val < k ∧ v = Pi.single i.rev 1}

theorem mem_oppFlag_iff {k : ℕ} {v : SplitBC.Index b n → F} :
    v ∈ oppFlag F b n k ↔ ∀ i : SplitBC.Index b n, k ≤ i.val → v i.rev = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x h =>
      obtain ⟨j, hj, rfl⟩ := h
      intro i hi
      have hij : i ≠ j := ne_of_gt (Fin.lt_def.mpr (hj.trans_le hi))
      exact Pi.single_eq_of_ne (fun e => hij (Fin.rev_injective e)) _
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
    by_cases hi : i.rev.val < k
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.rev, hi, ?_⟩)
      rw [Fin.rev_rev]
    · have := hv i.rev (le_of_not_gt hi)
      rw [Fin.rev_rev] at this
      simp [this]

theorem oppFlag_map_le_iff (G : Matrix (SplitBC.Index b n) (SplitBC.Index b n) F) (k : ℕ) :
    (oppFlag F b n k).map (Matrix.toLin' G) ≤ oppFlag F b n k ↔
      ∀ i j : SplitBC.Index b n, k ≤ i.val → j.val < k → G i.rev j.rev = 0 := by
  rw [Submodule.map_le_iff_le_comap]
  unfold oppFlag
  rw [Submodule.span_le]
  constructor
  · intro h i j hi hj
    have hv := Submodule.mem_comap.mp (h (show Pi.single j.rev (1 : F) ∈
      {v | ∃ l : SplitBC.Index b n, l.val < k ∧ v = Pi.single l.rev 1} from ⟨j, hj, rfl⟩))
    simpa only [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply] using
      mem_oppFlag_iff.mp hv i hi
  · rintro h _ ⟨j, hj, rfl⟩
    apply Submodule.mem_comap.mpr
    apply mem_oppFlag_iff.mpr
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    exact fun i hi => h i j hi hj

end Spaces

/-! ### Twisted involutions of monomial forms -/

omit [NeZero (2 : F)] in
theorem twist_monomial_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (κ : Fin N → Fˣ)
    (g : GeneralLinear N F) (x y : Fin N) :
    (SelfDualBlocks.twist (monomial σ κ) g : Matrix (Fin N) (Fin N) F) x y =
      (((κ x)⁻¹ : Fˣ) : F) * ((g⁻¹ : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) (σ y) (σ x) *
        (κ y : F) := by
  rw [SelfDualBlocks.twist_apply, Units.val_mul, Units.val_mul, inverseTranspose_coe,
    Matrix.mul_apply,
    Finset.sum_eq_single (σ y) (fun v _ hv => by simp [monomial_apply, hv]) (by simp),
    Matrix.mul_apply,
    Finset.sum_eq_single (σ x) (fun u _ hu => by simp [monomial_inv_apply, hu]) (by simp)]
  simp [monomial_apply, monomial_inv_apply]

omit [NeZero (2 : F)] in
theorem isBlockDiagonal_iff {N : ℕ} {lab : Fin N → ℤ} (X : Matrix (Fin N) (Fin N) F) :
    IsBlockDiagonal lab X ↔ IsUpper lab X ∧ IsLower lab X :=
  ⟨fun h => ⟨fun x y hxy => h x y (by omega), fun x y hxy => h x y (by omega)⟩,
    fun h x y hxy => (lt_or_gt_of_ne hxy).elim (h.2 x y) (h.1 x y)⟩

/-! ### The matrix model in the coordinates of a flag -/

/-- The permutation of the monomial matrix `flagGram s`. -/
def flagPerm (s : StandardFlag m d) : Equiv.Perm (Coord m) :=
  match s.wing with
  | none => pairPerm m
  | some _ => Fin.revPerm

/-- The coefficients of the monomial matrix `flagGram s`. -/
def flagCoeff (s : StandardFlag m d) : Coord m → Fˣ :=
  match s.wing with
  | none => gramCoeff m d
  | some _ => 1

theorem flagGram_eq (s : StandardFlag m d) :
    flagGram s = monomial (flagPerm s) (flagCoeff s) := by
  rcases s with ⟨c, _ | r⟩ <;> rfl

omit [NeZero (2 : F)] in
theorem flagPerm_label (s : StandardFlag m d) (y : Coord m) :
    SplitBC.cutLabel .sp (cells s) (flagPerm s y) = -SplitBC.cutLabel .sp (cells s) y := by
  rcases s with ⟨c, _ | r⟩
  · exact pairPerm_label c y
  · exact splitGram_label c.finish y

/-- A matrix written in the coordinates `basis s`. -/
def inBasis (s : StandardFlag m d) (x : GeneralLinear (SplitBC.size .sp (m + 1)) F) :
    GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  (basis s)⁻¹ * x * basis s

theorem twist_inBasis (s : StandardFlag m d) {x : GeneralLinear (SplitBC.size .sp (m + 1)) F}
    (hx : x ∈ points m d) : SelfDualBlocks.twist (flagGram s) (inBasis s x) = inBasis s x := by
  have h : inBasis s x ∈ Aubert.General.conjugateSubgroup (basis s)⁻¹ (points m d) := by
    rw [Aubert.General.mem_conjugateSubgroup, inv_inv, inBasis]
    convert hx using 1
    group
  exact (((isFormGroup_of s _ (transportedGram_basis s)).mem_iff _).mp h).1

theorem inBasis_apply (s : StandardFlag m d) {x : GeneralLinear (SplitBC.size .sp (m + 1)) F}
    (hx : x ∈ points m d) (i j : Coord m) :
    (inBasis s x : Matrix (Coord m) (Coord m) F) i j =
      (((flagCoeff s i)⁻¹ : Fˣ) : F) *
        (((inBasis s x)⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F)
          (flagPerm s j) (flagPerm s i) * (flagCoeff s j : F) := by
  calc (inBasis s x : Matrix (Coord m) (Coord m) F) i j =
      (SelfDualBlocks.twist (flagGram s) (inBasis s x) : Matrix (Coord m) (Coord m) F) i j := by
        rw [twist_inBasis s hx]
    _ = _ := by rw [flagGram_eq, twist_monomial_apply]

theorem inBasis_inv_apply (s : StandardFlag m d)
    {x : GeneralLinear (SplitBC.size .sp (m + 1)) F} (hx : x ∈ points m d) (i j : Coord m) :
    (((inBasis s x)⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) i j =
      (((flagCoeff s i)⁻¹ : Fˣ) : F) *
        (inBasis s x : Matrix (Coord m) (Coord m) F) (flagPerm s j) (flagPerm s i) *
          (flagCoeff s j : F) := by
  have h : SelfDualBlocks.twist (flagGram s) (inBasis s x)⁻¹ = (inBasis s x)⁻¹ := by
    rw [map_inv, twist_inBasis s hx]
  calc (((inBasis s x)⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) i j =
      (SelfDualBlocks.twist (flagGram s) (inBasis s x)⁻¹ : Matrix (Coord m) (Coord m) F) i j := by
        rw [h]
    _ = _ := by rw [flagGram_eq, twist_monomial_apply, inv_inv]

theorem isUpper_inBasis_iff (s : StandardFlag m d)
    {x : GeneralLinear (SplitBC.size .sp (m + 1)) F} (hx : x ∈ points m d) :
    IsUpper (SplitBC.cutLabel .sp (cells s)) (inBasis s x : Matrix (Coord m) (Coord m) F) ↔
      ∀ k ∈ (cells s).ends, (SplitBC.flag .sp (m + 1) F k).map
        (Matrix.toLin' (inBasis s x).val) = SplitBC.flag .sp (m + 1) F k := by
  rw [isUpper_iff_flags (cells s) (flagPerm_label s)
    (α := fun i => (((flagCoeff s i)⁻¹ : Fˣ) : F)) (β := fun j => (flagCoeff s j : F))
    (inBasis_apply s hx) (inBasis_inv_apply s hx)]
  refine forall₂_congr fun k _ => ?_
  rw [map_eq_iff, SplitBC.LeviBlocks.flag_map_le_iff, SplitBC.LeviBlocks.flag_map_le_iff]

theorem isLower_inBasis_iff (s : StandardFlag m d)
    {x : GeneralLinear (SplitBC.size .sp (m + 1)) F} (hx : x ∈ points m d) :
    IsLower (SplitBC.cutLabel .sp (cells s)) (inBasis s x : Matrix (Coord m) (Coord m) F) ↔
      ∀ k ∈ (cells s).ends, (oppFlag F .sp (m + 1) k).map
        (Matrix.toLin' (inBasis s x).val) = oppFlag F .sp (m + 1) k := by
  rw [isLower_iff_flags (cells s) (flagPerm_label s)
    (α := fun i => (((flagCoeff s i)⁻¹ : Fˣ) : F)) (β := fun j => (flagCoeff s j : F))
    (inBasis_apply s hx) (inBasis_inv_apply s hx)]
  refine forall₂_congr fun k _ => ?_
  rw [map_eq_iff, oppFlag_map_le_iff, oppFlag_map_le_iff]

/-! ### Transport of subspaces -/

variable (m F) in
/-- The coordinates `coord m` as a linear equivalence of coordinate spaces. -/
def transport : Space m F ≃ₗ[F] (Coord m → F) :=
  LinearEquiv.funCongrLeft F F (coordEquiv m).symm

omit [NeZero (2 : F)] in
theorem transport_apply (v : Space m F) (i : Index m) : transport m F v (coord m i) = v i := by
  simp [transport, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, ← coordEquiv_apply]

omit [NeZero (2 : F)] in
theorem transport_single (i : Index m) (a : F) :
    transport m F (Pi.single i a) = Pi.single (coord m i) a := by
  funext y
  obtain ⟨j, rfl⟩ := (coordEquiv m).surjective y
  rw [coordEquiv_apply, transport_apply]
  simp only [Pi.single_apply, (coord_injective m).eq_iff]

omit [NeZero (2 : F)] in
theorem toLin'_rep_comp (g : full m d) :
    Matrix.toLin' (rep m d g : Matrix (Coord m) (Coord m) F) ∘ₗ
        (transport m F : Space m F →ₗ[F] (Coord m → F)) =
      (transport m F : Space m F →ₗ[F] (Coord m → F)) ∘ₗ g.val.toLinearMap := by
  rw [coe_rep, Matrix.toLin'_reindex, matrix, Matrix.toLin'_toMatrix']
  refine LinearMap.ext fun v => funext fun y => ?_
  have hv : LinearMap.funLeft F F ⇑(coordEquiv m) (LinearMap.funLeft F F ⇑(coordEquiv m).symm v) =
      v := funext fun i => congrArg v ((coordEquiv m).symm_apply_apply i)
  simp [transport, LinearEquiv.funCongrLeft_apply, hv]

omit [NeZero (2 : F)] in
theorem map_transport_eq_iff (g : full m d) (W : Submodule F (Space m F)) :
    (W.map (transport m F : Space m F →ₗ[F] (Coord m → F))).map
        (Matrix.toLin' (rep m d g : Matrix (Coord m) (Coord m) F)) =
      W.map (transport m F : Space m F →ₗ[F] (Coord m → F)) ↔ W.map g.val.toLinearMap = W := by
  rw [← Submodule.map_comp, toLin'_rep_comp, Submodule.map_comp]
  exact (Submodule.map_injective_of_injective (transport m F).injective).eq_iff

omit [NeZero (2 : F)] in
theorem map_flag {k : ℕ} (hk : k ≤ m) :
    (flag m F k).map (transport m F : Space m F →ₗ[F] (Coord m → F)) =
      SplitBC.flag .sp (m + 1) F k := by
  rw [flag, Submodule.map_span, SplitBC.flag]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨coord m (.inl (some i)), hi, transport_single _ _⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨⟨j.val, by omega⟩, hj, rfl⟩, transport_single _ _⟩

omit [NeZero (2 : F)] in
theorem map_oppositeFlag {k : ℕ} (hk : k ≤ m) :
    (oppositeFlag m F k).map (transport m F : Space m F →ₗ[F] (Coord m → F)) =
      oppFlag F .sp (m + 1) k := by
  rw [oppositeFlag, Submodule.map_span, oppFlag]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨⟨i.val, by simp only [SplitBC.size]; omega⟩, hi, ?_⟩
    rw [transport_single]
    congr 1
    apply Fin.ext
    simp only [coord_val, position, Fin.val_rev, SplitBC.size]
    omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨_, ⟨⟨j.val, by omega⟩, hj, rfl⟩, ?_⟩
    rw [transport_single]
    congr 1
    apply Fin.ext
    have hj' := j.isLt
    rw [Fin.val_rev]
    simp only [coord_val, position, SplitBC.size] at hj' ⊢
    omega

omit [NeZero (2 : F)] in
theorem map_completion (r : F) :
    (completion m r).map (transport m F : Space m F →ₗ[F] (Coord m → F)) =
      SplitBC.flag .sp (m + 1) F m ⊔ F ∙ (Pi.single (mid m) r + Pi.single (mid' m) 1) := by
  rw [completion, Submodule.map_sup, map_flag le_rfl, Submodule.map_span, Set.image_singleton,
    LinearEquiv.coe_coe, map_add, transport_single, transport_single, coord_inl_none,
    coord_inr_none]

omit [NeZero (2 : F)] in
theorem map_oppositeCompletion (r : F) :
    (oppositeCompletion m r).map (transport m F : Space m F →ₗ[F] (Coord m → F)) =
      oppFlag F .sp (m + 1) m ⊔ F ∙ (Pi.single (mid m) (-r) + Pi.single (mid' m) 1) := by
  rw [oppositeCompletion, Submodule.map_sup, map_oppositeFlag le_rfl, Submodule.map_span,
    Set.image_singleton, LinearEquiv.coe_coe, map_add, transport_single, transport_single,
    coord_inl_none, coord_inr_none]

omit [NeZero (2 : F)] in
theorem flag_succ_mid :
    SplitBC.flag .sp (m + 1) F (m + 1) =
      SplitBC.flag .sp (m + 1) F m ⊔ F ∙ Pi.single (mid m) (1 : F) := by
  rw [SplitBC.flag, SplitBC.flag, sup_comm, ← Submodule.span_insert]
  congr 1
  ext v
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val = m
    · left
      rw [show i = mid m from Fin.ext h]
    · exact Or.inr ⟨i, by omega, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨mid m, by rw [val_mid]; omega, rfl⟩
    · exact ⟨i, by omega, rfl⟩

omit [NeZero (2 : F)] in
theorem oppFlag_succ_mid :
    oppFlag F .sp (m + 1) (m + 1) =
      oppFlag F .sp (m + 1) m ⊔ F ∙ Pi.single (mid' m) (1 : F) := by
  rw [oppFlag, oppFlag, sup_comm, ← Submodule.span_insert]
  congr 1
  ext v
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val = m
    · left
      rw [show i = mid m from Fin.ext h, rev_mid]
    · exact Or.inr ⟨i, by omega, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨mid m, by rw [val_mid]; omega, by rw [rev_mid]⟩
    · exact ⟨i, by omega, rfl⟩

/-! ### The wing coordinates on the flags -/

theorem toLin'_wingBasis (r : F) (hr : r ≠ 0) :
    Matrix.toLin' (wingBasis m r hr).val = wingMap m r :=
  Matrix.toLin'_toMatrix' _

omit [NeZero (2 : F)] in
theorem wing_entry_eq_zero {r : F} {i j : Coord m} (hj : j ≠ mid m) (hj' : j ≠ mid' m)
    (hij : i ≠ j) : wingMap m r (Pi.single j 1) i = 0 ∧ wingInvMap m r (Pi.single j 1) i = 0 := by
  have h1 : mid m ≠ j := Ne.symm hj
  have h2 : mid' m ≠ j := Ne.symm hj'
  simp only [wingMap_apply, wingInvMap_apply, Pi.single_apply, h1, h2, hij, ite_false]
  constructor <;> split_ifs <;> simp

theorem wingMap_flag {k : ℕ} {r : F} (hr : r ≠ 0) (hk : k ≤ m) :
    (SplitBC.flag .sp (m + 1) F k).map (wingMap m r) = SplitBC.flag .sp (m + 1) F k := by
  rw [← toLin'_wingBasis r hr, map_eq_iff, SplitBC.LeviBlocks.flag_map_le_iff,
    SplitBC.LeviBlocks.flag_map_le_iff]
  have hne : ∀ i j : Coord m, k ≤ i.val → j.val < k → j ≠ mid m ∧ j ≠ mid' m ∧ i ≠ j := by
    intro i j hi hj
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h, val_mid] at hj; omega
    · rw [h, val_mid'] at hj; omega
    · subst h; omega
  exact ⟨fun i j hi hj => (wing_entry_eq_zero (hne i j hi hj).1 (hne i j hi hj).2.1
      (hne i j hi hj).2.2).1,
    fun i j hi hj => (wing_entry_eq_zero (hne i j hi hj).1 (hne i j hi hj).2.1
      (hne i j hi hj).2.2).2⟩

theorem wingMap_oppFlag {k : ℕ} {r : F} (hr : r ≠ 0) (hk : k ≤ m) :
    (oppFlag F .sp (m + 1) k).map (wingMap m r) = oppFlag F .sp (m + 1) k := by
  rw [← toLin'_wingBasis r hr, map_eq_iff, oppFlag_map_le_iff, oppFlag_map_le_iff]
  have hne : ∀ i j : Coord m, k ≤ i.val → j.val < k →
      j.rev ≠ mid m ∧ j.rev ≠ mid' m ∧ i.rev ≠ j.rev := by
    intro i j hi hj
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h' := congrArg Fin.val h
      rw [Fin.val_rev, val_mid] at h'
      simp only [SplitBC.size] at h'
      omega
    · have h' := congrArg Fin.val h
      rw [Fin.val_rev, val_mid'] at h'
      simp only [SplitBC.size] at h'
      omega
    · have h' := Fin.rev_injective h
      subst h'
      omega
  exact ⟨fun i j hi hj => (wing_entry_eq_zero (hne i j hi hj).1 (hne i j hi hj).2.1
      (hne i j hi hj).2.2).1,
    fun i j hi hj => (wing_entry_eq_zero (hne i j hi hj).1 (hne i j hi hj).2.1
      (hne i j hi hj).2.2).2⟩

theorem wingMap_single_mid {r : F} (hr : r ≠ 0) :
    wingMap m r (Pi.single (mid m) 1) =
      ((2 * r)⁻¹ : F) • (Pi.single (mid m) r + Pi.single (mid' m) 1) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  funext y
  by_cases h : y = mid m
  · subst h
    simp [wingMap_apply, (mid_ne_mid' m).symm]
    field_simp
  · by_cases h' : y = mid' m
    · subst h'
      simp [wingMap_apply, (mid_ne_mid' m).symm]
    · simp [wingMap_apply, h, h']

theorem wingMap_single_mid' {r : F} (hr : r ≠ 0) :
    wingMap m r (Pi.single (mid' m) 1) =
      (-(2 * r)⁻¹ : F) • (Pi.single (mid m) (-r) + Pi.single (mid' m) 1) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  funext y
  by_cases h : y = mid m
  · subst h
    simp [wingMap_apply, mid_ne_mid' m]
    field_simp
  · by_cases h' : y = mid' m
    · subst h'
      simp [wingMap_apply, mid_ne_mid' m, (mid_ne_mid' m).symm]
      ring
    · simp [wingMap_apply, h, h']

theorem wingMap_flag_succ {r : F} (hr : r ≠ 0) :
    (SplitBC.flag .sp (m + 1) F (m + 1)).map (wingMap m r) =
      SplitBC.flag .sp (m + 1) F m ⊔ F ∙ (Pi.single (mid m) r + Pi.single (mid' m) 1) := by
  rw [flag_succ_mid, Submodule.map_sup, wingMap_flag hr le_rfl, Submodule.map_span,
    Set.image_singleton, wingMap_single_mid hr, Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ (inv_ne_zero (mul_ne_zero two_ne_zero hr)))]

theorem wingMap_oppFlag_succ {r : F} (hr : r ≠ 0) :
    (oppFlag F .sp (m + 1) (m + 1)).map (wingMap m r) =
      oppFlag F .sp (m + 1) m ⊔ F ∙ (Pi.single (mid m) (-r) + Pi.single (mid' m) 1) := by
  rw [oppFlag_succ_mid, Submodule.map_sup, wingMap_oppFlag hr le_rfl, Submodule.map_span,
    Set.image_singleton, wingMap_single_mid' hr, Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero hr))))]

/-! ### The spaces of a flag in the coordinates `basis s` -/

theorem basis_none (c : Cuts m) : basis (⟨c, none⟩ : StandardFlag m d) = 1 := rfl

theorem basis_some (c : Cuts m) (r : {r : F // r ^ 2 = d.val}) :
    basis (⟨c, some r⟩ : StandardFlag m d) = wingBasis m r.1 (wing_ne_zero r) := rfl

theorem flag_match (s : StandardFlag m d) {k : ℕ} (hk : k ∈ s.cuts.ends) :
    (SplitBC.flag .sp (m + 1) F k).map (Matrix.toLin' (basis s).val) =
      (flag m F k).map (transport m F : Space m F →ₗ[F] (Coord m → F)) := by
  have hkm := (s.cuts.bounds k hk).2
  rw [map_flag hkm]
  rcases s with ⟨c, _ | r⟩
  · rw [basis_none, Units.val_one, Matrix.toLin'_one, Submodule.map_id]
  · rw [basis_some, toLin'_wingBasis, wingMap_flag (wing_ne_zero r) hkm]

theorem oppFlag_match (s : StandardFlag m d) {k : ℕ} (hk : k ∈ s.cuts.ends) :
    (oppFlag F .sp (m + 1) k).map (Matrix.toLin' (basis s).val) =
      (oppositeFlag m F k).map (transport m F : Space m F →ₗ[F] (Coord m → F)) := by
  have hkm := (s.cuts.bounds k hk).2
  rw [map_oppositeFlag hkm]
  rcases s with ⟨c, _ | r⟩
  · rw [basis_none, Units.val_one, Matrix.toLin'_one, Submodule.map_id]
  · rw [basis_some, toLin'_wingBasis, wingMap_oppFlag (wing_ne_zero r) hkm]

theorem completion_match (c : Cuts m) (r : {r : F // r ^ 2 = d.val}) :
    (SplitBC.flag .sp (m + 1) F (m + 1)).map
        (Matrix.toLin' (basis (⟨c, some r⟩ : StandardFlag m d)).val) =
      (completion m r.val).map (transport m F : Space m F →ₗ[F] (Coord m → F)) := by
  rw [basis_some, toLin'_wingBasis, wingMap_flag_succ (wing_ne_zero r), map_completion]

theorem oppositeCompletion_match (c : Cuts m) (r : {r : F // r ^ 2 = d.val}) :
    (oppFlag F .sp (m + 1) (m + 1)).map
        (Matrix.toLin' (basis (⟨c, some r⟩ : StandardFlag m d)).val) =
      (oppositeCompletion m r.val).map (transport m F : Space m F →ₗ[F] (Coord m → F)) := by
  rw [basis_some, toLin'_wingBasis, wingMap_oppFlag_succ (wing_ne_zero r),
    map_oppositeCompletion]

omit [NeZero (2 : F)] in
theorem forall_spaces (s : StandardFlag m d) (P : Submodule F (Space m F) → Prop) :
    (∀ V ∈ s.spaces, P V) ↔
      (∀ k ∈ s.cuts.ends, P (flag m F k)) ∧ ∀ r ∈ s.wing, P (completion m r.val) := by
  constructor
  · intro h
    exact ⟨fun k hk => h _ (Or.inl ⟨k, hk, rfl⟩), fun r hr => h _ (Or.inr ⟨r, hr, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ V (⟨k, hk, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact h1 k hk
    · exact h2 r hr

omit [NeZero (2 : F)] in
theorem forall_oppositeSpaces (s : StandardFlag m d) (P : Submodule F (Space m F) → Prop) :
    (∀ V ∈ s.oppositeSpaces, P V) ↔
      (∀ k ∈ s.cuts.ends, P (oppositeFlag m F k)) ∧
        ∀ r ∈ s.wing, P (oppositeCompletion m r.val) := by
  constructor
  · intro h
    exact ⟨fun k hk => h _ (Or.inl ⟨k, hk, rfl⟩), fun r hr => h _ (Or.inr ⟨r, hr, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ V (⟨k, hk, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact h1 k hk
    · exact h2 r hr

/-- An isometry stabilizes the spaces of `s` exactly when its matrix in the coordinates
`basis s` stabilizes the coordinate flags of the cuts `cells s`. -/
theorem spaces_iff (s : StandardFlag m d) (g : full m d) :
    (∀ V ∈ s.spaces, V.map g.val.toLinearMap = V) ↔
      ∀ k ∈ (cells s).ends, (SplitBC.flag .sp (m + 1) F k).map
        (Matrix.toLin' (inBasis s (rep m d g)).val) = SplitBC.flag .sp (m + 1) F k := by
  rw [forall_spaces]
  have hflag : ∀ k ∈ s.cuts.ends, ((flag m F k).map g.val.toLinearMap = flag m F k ↔
      (SplitBC.flag .sp (m + 1) F k).map (Matrix.toLin' (inBasis s (rep m d g)).val) =
        SplitBC.flag .sp (m + 1) F k) := by
    intro k hk
    rw [inBasis, ← map_conj_eq_iff, flag_match s hk, map_transport_eq_iff]
  rcases s with ⟨c, _ | r⟩
  · change _ ↔ ∀ k ∈ c.ends, _
    constructor
    · exact fun h k hk => (hflag k hk).mp (h.1 k hk)
    · exact fun h => ⟨fun k hk => (hflag k hk).mpr (h k hk),
        fun r hr => absurd hr (Option.not_mem_none r)⟩
  · change _ ↔ ∀ k ∈ insert (m + 1) c.ends, _
    rw [Finset.forall_mem_insert]
    have hc : (completion m r.val).map g.val.toLinearMap = completion m r.val ↔
        (SplitBC.flag .sp (m + 1) F (m + 1)).map
          (Matrix.toLin' (inBasis (⟨c, some r⟩ : StandardFlag m d) (rep m d g)).val) =
          SplitBC.flag .sp (m + 1) F (m + 1) := by
      rw [inBasis, ← map_conj_eq_iff, completion_match, map_transport_eq_iff]
    constructor
    · exact fun h => ⟨hc.mp (h.2 r rfl), fun k hk => (hflag k hk).mp (h.1 k hk)⟩
    · rintro ⟨h0, h1⟩
      refine ⟨fun k hk => (hflag k hk).mpr (h1 k hk), fun r' hr' => ?_⟩
      cases Option.some_injective _ hr'
      exact hc.mpr h0

/-- An isometry stabilizes the opposite spaces of `s` exactly when its matrix in the
coordinates `basis s` stabilizes the opposite coordinate flags of the cuts `cells s`. -/
theorem oppositeSpaces_iff (s : StandardFlag m d) (g : full m d) :
    (∀ V ∈ s.oppositeSpaces, V.map g.val.toLinearMap = V) ↔
      ∀ k ∈ (cells s).ends, (oppFlag F .sp (m + 1) k).map
        (Matrix.toLin' (inBasis s (rep m d g)).val) = oppFlag F .sp (m + 1) k := by
  rw [forall_oppositeSpaces]
  have hflag : ∀ k ∈ s.cuts.ends, ((oppositeFlag m F k).map g.val.toLinearMap =
      oppositeFlag m F k ↔
      (oppFlag F .sp (m + 1) k).map (Matrix.toLin' (inBasis s (rep m d g)).val) =
        oppFlag F .sp (m + 1) k) := by
    intro k hk
    rw [inBasis, ← map_conj_eq_iff, oppFlag_match s hk, map_transport_eq_iff]
  rcases s with ⟨c, _ | r⟩
  · change _ ↔ ∀ k ∈ c.ends, _
    constructor
    · exact fun h k hk => (hflag k hk).mp (h.1 k hk)
    · exact fun h => ⟨fun k hk => (hflag k hk).mpr (h k hk),
        fun r hr => absurd hr (Option.not_mem_none r)⟩
  · change _ ↔ ∀ k ∈ insert (m + 1) c.ends, _
    rw [Finset.forall_mem_insert]
    have hc : (oppositeCompletion m r.val).map g.val.toLinearMap = oppositeCompletion m r.val ↔
        (oppFlag F .sp (m + 1) (m + 1)).map
          (Matrix.toLin' (inBasis (⟨c, some r⟩ : StandardFlag m d) (rep m d g)).val) =
          oppFlag F .sp (m + 1) (m + 1) := by
      rw [inBasis, ← map_conj_eq_iff, oppositeCompletion_match, map_transport_eq_iff]
    constructor
    · exact fun h => ⟨hc.mp (h.2 r rfl), fun k hk => (hflag k hk).mp (h.1 k hk)⟩
    · rintro ⟨h0, h1⟩
      refine ⟨fun k hk => (hflag k hk).mpr (h1 k hk), fun r' hr' => ?_⟩
      cases Option.some_injective _ hr'
      exact hc.mpr h0

/-! ### The parabolic and the Levi subgroup -/

theorem rep_mem_parabolic_iff (s : StandardFlag m d) (g : special m d) :
    rep m d g.val ∈ Aubert.General.conjugateSubgroup (basis s)
        ((shape (SplitBC.cutLabel .sp (cells s))).parabolic F) ↔ g.val ∈ s.connectedP := by
  rw [Aubert.General.mem_conjugateSubgroup, mem_parabolic_iff F (SplitBC.cutLabel_monotone _)]
  change IsUpper _ (inBasis s (rep m d g.val) : Matrix (Coord m) (Coord m) F) ↔ _
  rw [isUpper_inBasis_iff s (rep_mem_points g), ← spaces_iff]
  simp only [StandardFlag.connectedP, Subgroup.mem_inf, Subgroup.mem_iInf, g.2, true_and]
  rfl

theorem rep_mem_levi_iff (s : StandardFlag m d) (g : special m d) :
    rep m d g.val ∈ Aubert.General.conjugateSubgroup (basis s)
        ((shape (SplitBC.cutLabel .sp (cells s))).leviSubgroup F) ↔ g.val ∈ s.connectedM := by
  rw [Aubert.General.mem_conjugateSubgroup,
    mem_leviSubgroup_iff F (SplitBC.cutLabel_monotone _)]
  change IsBlockDiagonal _ (inBasis s (rep m d g.val) : Matrix (Coord m) (Coord m) F) ↔ _
  rw [isBlockDiagonal_iff, isUpper_inBasis_iff s (rep_mem_points g),
    isLower_inBasis_iff s (rep_mem_points g), ← spaces_iff, ← oppositeSpaces_iff]
  simp only [StandardFlag.connectedM, StandardFlag.connectedP, Subgroup.mem_inf,
    Subgroup.mem_iInf, g.2, true_and]
  rfl

end Comparison

open Comparison

section Padic

open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}

theorem standardParabolic_P (s : StandardFlag m d) :
    (standardParabolic F s).P =
      (s.connectedP.subgroupOf (special m d)).map (specialEquiv m d).toMonoidHom := by
  ext x
  obtain ⟨g, rfl⟩ := (specialEquiv m d).surjective x
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, Subgroup.mem_subgroupOf]
  exact rep_mem_parabolic_iff s g

theorem standardParabolic_M (s : StandardFlag m d) :
    (standardParabolic F s).M =
      (s.connectedM.subgroupOf (special m d)).map (specialEquiv m d).toMonoidHom := by
  ext x
  obtain ⟨g, rfl⟩ := (specialEquiv m d).surjective x
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, Subgroup.mem_subgroupOf]
  exact rep_mem_levi_iff s g

theorem connectedM_le_special (s : StandardFlag m d) : s.connectedM ≤ special m d :=
  inf_le_left.trans inf_le_left

/-- The connected Levi subgroup `s.connectedM` is the Levi subgroup of `standardParabolic F s`. -/
def leviEquiv (s : StandardFlag m d) : s.connectedM ≃* (standardParabolic F s).M :=
  (Subgroup.subgroupOfEquivOfLe (connectedM_le_special F s)).symm.trans
    ((Subgroup.equivMapOfInjective _ (specialEquiv m d).toMonoidHom
      (specialEquiv m d).injective).trans
        (MulEquiv.subgroupCongr (standardParabolic_M F s).symm))

theorem leviEquiv_apply (s : StandardFlag m d) (g : s.connectedM) (i j : Index m) :
    ((leviEquiv F s g).val.val : Matrix (Coord m) (Coord m) F.Carrier) (coord m i)
        (coord m j) = g.val.val (Pi.single j 1) i := by
  change (rep m d g.val : Matrix (Coord m) (Coord m) F.Carrier) (coord m i) (coord m j) = _
  rw [rep_apply, matrix, LinearMap.toMatrix'_apply]
  rfl

end Padic

theorem comparisonStatement : ComparisonStatement.{u} := fun F m d =>
  ⟨specialEquiv m d, fun g i j => rep_apply g.val i j,
    fun s => ⟨standardParabolic_P F s, standardParabolic_M F s⟩⟩

theorem blockLeviProductStatement : BlockLeviProductStatement.{u} := by
  intro p _ F m d s hs
  have : CharZero F.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective
  obtain ⟨⟨e, he⟩, -⟩ := blockLevi F.Carrier m d s hs
  exact ⟨e.trans (leviEquiv F s), fun a h i j => by
    rw [MulEquiv.trans_apply, leviEquiv_apply, he]⟩

theorem wingLeviProductStatement : WingLeviProductStatement.{u} := by
  intro p _ F m d c r
  have : CharZero F.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective
  obtain ⟨⟨e, he⟩, -⟩ := wingLevi F.Carrier m d c r
  exact ⟨e.trans (leviEquiv F _), fun a i j => by
    rw [MulEquiv.trans_apply, leviEquiv_apply, he]⟩

theorem leviHypothesesStatement : LeviHypothesesStatement.{u} :=
  ⟨comparisonStatement, blockLeviProductStatement, wingLeviProductStatement⟩

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
