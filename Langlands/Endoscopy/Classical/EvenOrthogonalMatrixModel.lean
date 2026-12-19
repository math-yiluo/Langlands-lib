import Langlands.Endoscopy.Classical.SplitBCParabolic
import Langlands.Representation.Aubert.General.ConjugateParabolic

/-! # A matrix model of the quasi-split even special orthogonal group

The rational model `EvenOrthogonal.form m d` of AGIKMS §§1.2 and A.3 lives on the coordinates
`Index m`. Numbering them by `EvenOrthogonal.position` (`0, …, m-1` for the left axes, `m` and
`m + 1` for the binary plane, `2m+1-i` for the right axis `i`) turns the special orthogonal
group into a subgroup `points m d` of `GL_{2m+2}(F)`, the fixed points of `g ↦ J⁻¹ (gᵀ)⁻¹ J`
of determinant one, where `J` has entries `1` at `(x, 2m+1-x)` off the binary plane and the
diagonal entries `2`, `-2d` on it.

A standard flag without wing is block upper triangular in these coordinates, with the labels
`SplitBC.cutLabel .sp` of its cuts. A wing `r` (a square root of `d`) is block upper triangular
after the change of basis `wingBasis r`, which replaces the binary plane by the two isotropic
axes of §A.3; there the form is the antidiagonal matrix with entries `1`.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open GeneralLinear SelfDualBlocks
open scoped _root_.Matrix

universe u

/-! ### Coordinates and the form -/

/-- The coordinates `0, …, 2m+1` of the matrix model. -/
abbrev Coord (m : ℕ) := SplitBC.Index .sp (m + 1)

/-- The first coordinate of the binary plane. -/
def mid (m : ℕ) : Coord m := ⟨m, by simp only [SplitBC.size]; omega⟩

/-- The second coordinate of the binary plane. -/
def mid' (m : ℕ) : Coord m := ⟨m + 1, by simp only [SplitBC.size]; omega⟩

theorem val_mid (m : ℕ) : ((mid m : Coord m) : ℕ) = m := rfl

theorem val_mid' (m : ℕ) : ((mid' m : Coord m) : ℕ) = m + 1 := rfl

theorem mid_ne_mid' (m : ℕ) : mid m ≠ mid' m := by
  intro h
  have := congrArg Fin.val h
  simp only [val_mid, val_mid'] at this
  omega

theorem rev_mid (m : ℕ) : (mid m).rev = mid' m := by
  apply Fin.ext
  rw [Fin.val_rev, val_mid, val_mid']
  simp only [SplitBC.size]
  omega

theorem rev_mid' (m : ℕ) : (mid' m).rev = mid m := by
  rw [← rev_mid, Fin.rev_rev]

/-- The permutation along which the form pairs the coordinates: `x ↦ 2m+1-x` off the binary
plane, the identity on it. -/
def pairPerm (m : ℕ) : Equiv.Perm (Coord m) :=
  Fin.revPerm.trans (Equiv.swap (mid m) (mid' m))

theorem pairPerm_apply (m : ℕ) (y : Coord m) :
    pairPerm m y = Equiv.swap (mid m) (mid' m) y.rev := rfl

theorem pairPerm_of_ne {m : ℕ} {y : Coord m} (h : y ≠ mid m) (h' : y ≠ mid' m) :
    pairPerm m y = y.rev := by
  rw [pairPerm_apply, Equiv.swap_apply_of_ne_of_ne]
  · intro hy
    apply h'
    rw [← rev_mid, ← hy, Fin.rev_rev]
  · intro hy
    apply h
    rw [← rev_mid', ← hy, Fin.rev_rev]

theorem pairPerm_mid (m : ℕ) : pairPerm m (mid m) = mid m := by
  rw [pairPerm_apply, rev_mid, Equiv.swap_apply_right]

theorem pairPerm_mid' (m : ℕ) : pairPerm m (mid' m) = mid' m := by
  rw [pairPerm_apply, rev_mid', Equiv.swap_apply_left]

variable {m : ℕ} {F : Type u} [Field F] [NeZero (2 : F)]

variable (m) in
/-- The coefficients of the form: `2` and `-2d` on the binary plane, `1` elsewhere. -/
def gramCoeff (d : Fˣ) (y : Coord m) : Fˣ :=
  if y = mid m then Units.mk0 2 two_ne_zero
  else if y = mid' m then -(Units.mk0 2 two_ne_zero * d) else 1

variable (m) in
/-- The Gram matrix of `EvenOrthogonal.form m d` in the coordinates `position`. -/
def gramUnit (d : Fˣ) : GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  monomial (pairPerm m) (gramCoeff m d)

variable (m) in
/-- The quasi-split special orthogonal group `SO_{2m+2}` of discriminant `d` as a subgroup of
`GL_{2m+2}(F)`. -/
def points (d : Fˣ) : Subgroup (GeneralLinear (SplitBC.size .sp (m + 1)) F) :=
  UnitaryGroup.ofForm (AlgHom.id F F) (gramUnit m d : Matrix (Coord m) (Coord m) F) ⊓
    determinant.ker

theorem mem_points_iff (d : Fˣ) (g : GeneralLinear (SplitBC.size .sp (m + 1)) F) :
    g ∈ points m d ↔ SelfDualBlocks.twist (gramUnit m d) g = g ∧ g ∈ determinant.ker := by
  rw [points, Subgroup.mem_inf, UnitaryGroup.mem_ofForm_iff, twist_eq_self_iff]
  rfl

omit [NeZero (2 : F)] in
theorem unipotentSubgroup_le_ker_det {N : ℕ} {lab : Fin N → ℤ} (hlab : Monotone lab) :
    (shape lab).unipotentSubgroup F ≤ determinant.ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, det_eq_one_of_mem_unipotentSubgroup F hlab hg]
  rfl

omit [NeZero (2 : F)] in
theorem oppositeUnipotentSubgroup_le_ker_det {N : ℕ} {lab : Fin N → ℤ} (hlab : Monotone lab) :
    (shape lab).oppositeUnipotentSubgroup F ≤ determinant.ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply,
    det_eq_one_of_mem_oppositeUnipotentSubgroup F hlab hg]
  rfl

/-! ### Cuts and labels -/

/-- The cuts of a flag of `SO_{2m+2}` viewed as cuts of rank `m + 1`. -/
def _root_.Langlands.Endoscopy.EvenOrthogonal.Cuts.widen (c : Cuts m) : Cuts (m + 1) where
  ends := c.ends
  bounds k hk := ⟨(c.bounds k hk).1, Nat.le_succ_of_le (c.bounds k hk).2⟩

theorem _root_.Langlands.Endoscopy.EvenOrthogonal.Cuts.last_widen (c : Cuts m) : c.widen.last = c.last := rfl

/-- Without wing, the binary plane has label zero. -/
theorem cutLabel_widen_mid (c : Cuts m) : SplitBC.cutLabel .sp c.widen (mid m) = 0 := by
  have hl : c.widen.last ≤ m := Cuts.last_widen c ▸ SplitBC.last_le c
  rw [SplitBC.cutLabel, ite_eq_right (by rw [val_mid]; omega), ite_eq_right]
  rw [rev_mid, val_mid']
  omega

theorem cutLabel_widen_mid' (c : Cuts m) : SplitBC.cutLabel .sp c.widen (mid' m) = 0 := by
  have h := SplitBC.cutLabel_isSelfDual (b := .sp) c.widen (mid m)
  rw [rev_mid, cutLabel_widen_mid, neg_zero] at h
  exact h

theorem pairPerm_label (c : Cuts m) (y : Coord m) :
    SplitBC.cutLabel .sp c.widen (pairPerm m y) = -SplitBC.cutLabel .sp c.widen y := by
  by_cases h : y = mid m
  · rw [h, pairPerm_mid, cutLabel_widen_mid, neg_zero]
  by_cases h' : y = mid' m
  · rw [h', pairPerm_mid', cutLabel_widen_mid', neg_zero]
  rw [pairPerm_of_ne h h', SplitBC.cutLabel_isSelfDual]

/-- The rational matrix model is the fixed point group of the label shape of a flag without
wing. -/
theorem isFormGroup_widen (d : Fˣ) (c : Cuts m) :
    IsFormGroup (SplitBC.cutLabel .sp c.widen) (gramUnit m d) (points m d) determinant.ker where
  monotone := SplitBC.cutLabel_monotone c.widen
  reversing := monomial_isReversing _ _ (pairPerm_label c)
  mem_iff := mem_points_iff d
  unipotent_le := unipotentSubgroup_le_ker_det (SplitBC.cutLabel_monotone c.widen)
  opposite_le := oppositeUnipotentSubgroup_le_ker_det (SplitBC.cutLabel_monotone c.widen)

/-! ### Change of basis -/

omit [NeZero (2 : F)] in
/-- Twisting by a form commutes with conjugation, at the cost of transforming the form. -/
theorem twist_conj {N : ℕ} (J B x : GeneralLinear N F) :
    SelfDualBlocks.twist J (B * x * B⁻¹) =
      B * SelfDualBlocks.twist ((inverseTranspose N F B)⁻¹ * J * B) x * B⁻¹ := by
  simp only [SelfDualBlocks.twist_apply, map_mul, map_inv]
  group

theorem conj_mem_points_iff (d : Fˣ) (B x : GeneralLinear (SplitBC.size .sp (m + 1)) F) :
    B * x * B⁻¹ ∈ points m d ↔
      SelfDualBlocks.twist ((inverseTranspose _ F B)⁻¹ * gramUnit m d * B) x = x ∧
        x ∈ determinant.ker := by
  rw [mem_points_iff, twist_conj, mul_left_inj, mul_right_inj, MonoidHom.mem_ker,
    MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_comm (determinant B),
    mul_inv_cancel_right]

omit [NeZero (2 : F)] in
/-- A sum over the coordinates is determined by its terms off the binary plane and the sum of
its two terms on it. -/
theorem sum_eq_sum_of_mid {f g : Coord m → F}
    (hoff : ∀ y, y ≠ mid m → y ≠ mid' m → f y = g y)
    (hmid : f (mid m) + f (mid' m) = g (mid m) + g (mid' m)) :
    ∑ y, f y = ∑ y, g y := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_add_of_mem (mid m) (mid' m) (Finset.mem_univ _) (Finset.mem_univ _)
      (mid_ne_mid' m) (fun y _ hy => sub_eq_zero.mpr (hoff y hy.1 hy.2))]
  rw [sub_add_sub_comm, hmid, sub_self]

omit [NeZero (2 : F)] in
theorem transpose_mul_monomial_mul_apply {N : ℕ} (A A' : Matrix (Fin N) (Fin N) F)
    (σ : Equiv.Perm (Fin N)) (c : Fin N → Fˣ) (i j : Fin N) :
    (Aᵀ * (monomial σ c : Matrix (Fin N) (Fin N) F) * A') i j =
      ∑ l, A (σ l) i * c l * A' l j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ l)]
  · simp [monomial_apply]
  · intro k _ hk
    simp [monomial_apply, hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable (m) in
/-- The coordinate change of a wing `r`: the binary plane coordinates `(v_m, v_{m+1})` become
`((v_m + v_{m+1})/2, (v_m - v_{m+1})/(2r))`. Its columns at `m` and `m + 1` are the vectors
`leftAxis m r m` and `rightAxis m r m` of the binary plane. -/
def wingMap (r : F) : (Coord m → F) →ₗ[F] (Coord m → F) where
  toFun v y := if y = mid m then (v (mid m) + v (mid' m)) / 2
    else if y = mid' m then (v (mid m) - v (mid' m)) / (2 * r) else v y
  map_add' v w := by
    funext y
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' a v := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

variable (m) in
/-- The inverse coordinate change of a wing `r`. -/
def wingInvMap (r : F) : (Coord m → F) →ₗ[F] (Coord m → F) where
  toFun w y := if y = mid m then w (mid m) + r * w (mid' m)
    else if y = mid' m then w (mid m) - r * w (mid' m) else w y
  map_add' v w := by
    funext y
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' a v := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

omit [NeZero (2 : F)] in
theorem wingMap_apply (r : F) (v : Coord m → F) (y : Coord m) :
    wingMap m r v y = if y = mid m then (v (mid m) + v (mid' m)) / 2
      else if y = mid' m then (v (mid m) - v (mid' m)) / (2 * r) else v y := rfl

omit [NeZero (2 : F)] in
theorem wingInvMap_apply (r : F) (w : Coord m → F) (y : Coord m) :
    wingInvMap m r w y = if y = mid m then w (mid m) + r * w (mid' m)
      else if y = mid' m then w (mid m) - r * w (mid' m) else w y := rfl

theorem wingMap_comp_wingInvMap {r : F} (hr : r ≠ 0) :
    (wingMap m r).comp (wingInvMap m r) = LinearMap.id := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  refine LinearMap.ext fun w => funext fun y => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, wingMap_apply, wingInvMap_apply,
    (mid_ne_mid' m).symm, ↓reduceIte]
  split_ifs with h h'
  · rw [h]; field_simp; ring
  · rw [h']; field_simp; ring
  · rfl

theorem wingInvMap_comp_wingMap {r : F} (hr : r ≠ 0) :
    (wingInvMap m r).comp (wingMap m r) = LinearMap.id := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  refine LinearMap.ext fun w => funext fun y => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, wingMap_apply, wingInvMap_apply,
    (mid_ne_mid' m).symm, ↓reduceIte]
  split_ifs with h h'
  · rw [h]; field_simp; ring
  · rw [h']; field_simp; ring
  · rfl

variable (m) in
/-- The basis change of a wing `r ≠ 0`: the identity off the binary plane, whose two
coordinate vectors it replaces by the isotropic vectors `leftAxis m r m` and
`rightAxis m r m`. -/
def wingBasis (r : F) (hr : r ≠ 0) : GeneralLinear (SplitBC.size .sp (m + 1)) F where
  val := LinearMap.toMatrix' (wingMap m r)
  inv := LinearMap.toMatrix' (wingInvMap m r)
  val_inv := by
    rw [← LinearMap.toMatrix'_comp, wingMap_comp_wingInvMap hr, LinearMap.toMatrix'_id]
  inv_val := by
    rw [← LinearMap.toMatrix'_comp, wingInvMap_comp_wingMap hr, LinearMap.toMatrix'_id]

theorem wingBasis_apply (r : F) (hr : r ≠ 0) (x y : Coord m) :
    (wingBasis m r hr : Matrix (Coord m) (Coord m) F) x y = wingMap m r (Pi.single y 1) x :=
  rfl

variable (m) in
/-- The split Gram matrix: entries `1` on the antidiagonal. -/
def splitGram : GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  monomial Fin.revPerm 1

/-- The form of discriminant `d = r²` in the wing coordinates is split. -/
theorem wingMap_form {d : Fˣ} {r : F} (hr : r ≠ 0) (hd : r ^ 2 = d) (u v : Coord m → F) :
    ∑ l, wingMap m r u (pairPerm m l) * gramCoeff m d l * wingMap m r v l =
      ∑ l, u l.rev * v l := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  apply sum_eq_sum_of_mid
  · intro y hy hy'
    have hry : y.rev ≠ mid m := fun h => hy' (by rw [← Fin.rev_rev y, h, rev_mid])
    have hry' : y.rev ≠ mid' m := fun h => hy (by rw [← Fin.rev_rev y, h, rev_mid'])
    rw [pairPerm_of_ne hy hy']
    simp only [wingMap_apply, gramCoeff, hry, hry', hy, hy', ↓reduceIte, Units.val_one, mul_one]
  · rw [pairPerm_mid, pairPerm_mid', rev_mid, rev_mid']
    simp only [wingMap_apply, gramCoeff, (mid_ne_mid' m).symm, ↓reduceIte,
      Units.val_neg, Units.val_mul, Units.val_mk0, ← hd]
    field_simp
    ring

/-- The wing basis splits the form: `Bᵀ J B` is the antidiagonal matrix of ones. -/
theorem wingBasis_transpose_mul_mul {d : Fˣ} {r : F} (hr : r ≠ 0) (hd : r ^ 2 = d) :
    (wingBasis m r hr : Matrix (Coord m) (Coord m) F)ᵀ *
        (gramUnit m d : Matrix (Coord m) (Coord m) F) * (wingBasis m r hr) =
      ((splitGram m : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) := by
  ext i j
  rw [gramUnit, transpose_mul_monomial_mul_apply]
  simp only [wingBasis_apply]
  rw [wingMap_form hr hd, splitGram, monomial_apply, Finset.sum_eq_single j]
  · simp only [Pi.single_apply, Fin.revPerm_apply, Pi.one_apply, Units.val_one]
    by_cases h : i = j.rev
    · simp [h]
    · have h' : j.rev ≠ i := fun e => h e.symm
      simp [h, h']
  · intro l _ hl
    simp [Pi.single_apply, hl]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem wingBasis_twist_form {d : Fˣ} {r : F} (hr : r ≠ 0) (hd : r ^ 2 = d) :
    (inverseTranspose _ F (wingBasis m r hr))⁻¹ * gramUnit m d * wingBasis m r hr =
      splitGram m := by
  apply Units.ext
  rw [← map_inv, Units.val_mul, Units.val_mul, inverseTranspose_coe, inv_inv]
  exact wingBasis_transpose_mul_mul hr hd

theorem splitGram_label {k : ℕ} (c : Cuts k) (y : Fin (SplitBC.size .sp k)) :
    SplitBC.cutLabel .sp c (Fin.revPerm y) = -SplitBC.cutLabel .sp c y := by
  rw [Fin.revPerm_apply, SplitBC.cutLabel_isSelfDual]

/-- In the coordinates of a wing, the matrix model is the fixed point group of the label
shape of the completed flag. -/
theorem isFormGroup_wing {d : Fˣ} {r : F} (hr : r ≠ 0) (hd : r ^ 2 = d) (c : Cuts m) :
    IsFormGroup (SplitBC.cutLabel .sp c.finish) (splitGram m)
      (Aubert.General.conjugateSubgroup (wingBasis m r hr)⁻¹ (points m d))
      determinant.ker where
  monotone := SplitBC.cutLabel_monotone c.finish
  reversing := monomial_isReversing _ _ (splitGram_label c.finish)
  mem_iff x := by
    rw [Aubert.General.mem_conjugateSubgroup, inv_inv, conj_mem_points_iff,
      wingBasis_twist_form hr hd]
  unipotent_le := unipotentSubgroup_le_ker_det (SplitBC.cutLabel_monotone c.finish)
  opposite_le := oppositeUnipotentSubgroup_le_ker_det (SplitBC.cutLabel_monotone c.finish)

/-! ### Labels of completed flags -/

omit [NeZero (2 : F)] in
theorem cutLabel_neg_of_lt_last {k : ℕ} {c : Cuts k} {x : Fin (SplitBC.size .sp k)}
    (h : (x : ℕ) < c.last) : SplitBC.cutLabel .sp c x < 0 := by
  have hne : c.ends.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    simp [Cuts.last, he] at h
  obtain ⟨a, ha, hla⟩ := Finset.exists_mem_eq_sup c.ends hne id
  have hx : ¬ a ≤ (x : ℕ) := by
    unfold Cuts.last at h
    rw [hla] at h
    simp only [id] at h
    omega
  have hcard : (c.ends.filter (· ≤ (x : ℕ))).card < c.ends.card :=
    Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨a, ha, hx⟩)
  simp only [SplitBC.cutLabel, h, ↓reduceIte]
  omega

theorem _root_.Langlands.Endoscopy.EvenOrthogonal.Cuts.last_finish (c : Cuts m) :
    c.finish.last = m + 1 := by
  unfold Cuts.last Cuts.finish
  rw [Finset.sup_insert]
  exact sup_eq_left.mpr ((SplitBC.last_le c).trans (Nat.le_succ m))

omit [NeZero (2 : F)] in
/-- A completed flag has no coordinate of label zero. -/
theorem cutLabel_finish_ne_zero (c : Cuts m) (y : Coord m) :
    SplitBC.cutLabel .sp c.finish y ≠ 0 := by
  have hl := Cuts.last_finish c
  have hy := y.isLt
  by_cases h : (y : ℕ) < m + 1
  · exact (cutLabel_neg_of_lt_last (by rw [hl]; exact h)).ne
  · have hry : (y.rev : ℕ) < c.finish.last := by
      rw [hl, Fin.val_rev]
      simp only [SplitBC.size] at hy ⊢
      omega
    have := cutLabel_neg_of_lt_last hry
    rw [SplitBC.cutLabel_isSelfDual] at this
    omega

omit [NeZero (2 : F)] in
theorem card_neg_finish (c : Cuts m) :
    (Finset.univ.filter fun x : Coord m => SplitBC.cutLabel .sp c.finish x < 0).card =
      m + 1 := by
  have h1 : (Finset.univ.filter fun x : Coord m => SplitBC.cutLabel .sp c.finish x < 0).card +
      (Finset.univ.filter fun x : Coord m => SplitBC.cutLabel .sp c.finish x = 0).card +
      (Finset.univ.filter fun x : Coord m => SplitBC.cutLabel .sp c.finish x < 0).card =
        SplitBC.size .sp (m + 1) := by
    have := card_neg_add_card_zero_add_card_pos (SplitBC.cutLabel .sp c.finish)
    rw [← card_neg_eq_card_pos (SplitBC.cutLabel_isSelfDual c.finish)] at this
    exact this
  have h0 : (Finset.univ.filter fun x : Coord m =>
      SplitBC.cutLabel .sp c.finish x = 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    exact cutLabel_finish_ne_zero c x
  have hs : SplitBC.size .sp (m + 1) = 2 * (m + 1) := by simp [SplitBC.size]
  omega

/-! ### Monomial matrices preserving a monomial form -/

omit [NeZero (2 : F)] in
/-- A monomial matrix preserves the monomial form `monomial τ s` when its permutation
commutes with `τ` and its coefficients satisfy `c (τ y) · c y · s (σ y) = s y`. -/
theorem monomial_transpose_mul_monomial {N : ℕ} (σ τ : Equiv.Perm (Fin N))
    (c s : Fin N → Fˣ) (hcomm : ∀ y, σ (τ y) = τ (σ y))
    (hc : ∀ y, (c (τ y) : F) * c y * s (σ y) = s y) :
    (monomial σ c : Matrix (Fin N) (Fin N) F)ᵀ * (monomial τ s : Matrix (Fin N) (Fin N) F) *
        (monomial σ c : Matrix (Fin N) (Fin N) F) =
      (monomial τ s : Matrix (Fin N) (Fin N) F) := by
  ext i j
  rw [transpose_mul_monomial_mul_apply, Finset.sum_eq_single (σ j)]
  · rw [← hcomm]
    by_cases h : i = τ j
    · subst h
      simp only [monomial_apply, ↓reduceIte]
      linear_combination hc j
    · have h' : σ (τ j) ≠ σ i := fun e => h (σ.injective e).symm
      simp [monomial_apply, h, h']
  · intro l _ hl
    simp [monomial_apply, hl]
  · simp

omit [NeZero (2 : F)] in
theorem twist_monomial {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (c s : Fin N → Fˣ)
    (hcomm : ∀ y, σ (τ y) = τ (σ y)) (hc : ∀ y, (c (τ y) : F) * c y * s (σ y) = s y) :
    SelfDualBlocks.twist (monomial τ s) (monomial σ c) = monomial σ c :=
  (twist_eq_self_iff _ _).mpr (monomial_transpose_mul_monomial σ τ c s hcomm hc)

/-! ### The long matrices -/

variable (F) in
/-- The sign corrections turning the long representative of `Sp_{2m+2}` into that of
`SO_{2m+2}`: `-1` at the coordinates of negative label, and `(-1)^k` at `m + 1` if that
coordinate has label zero, where `k` is the number of coordinates of negative label. -/
def signFix (c : Cuts (m + 1)) (y : Coord m) : Fˣ :=
  (if SplitBC.cutLabel .sp c y < 0 then -1 else 1) *
    if y = mid' m ∧ SplitBC.cutLabel .sp c y = 0 then
      (-1) ^ (Finset.univ.filter fun x : Coord m => SplitBC.cutLabel .sp c x < 0).card
    else 1

variable (F) in
/-- The coefficients of the long matrix of the cuts `c`. -/
def longCoeff (c : Cuts (m + 1)) (y : Coord m) : Fˣ :=
  SplitBC.longCoeff .sp F c y * signFix F c y

variable (F) in
/-- The monomial matrix `y ↦ longCoeff y · e (longPerm y)` of the cuts `c`, a representative of
`w₀ w₀^M` in coordinates in which the flag is standard. -/
def longMatrix (c : Cuts (m + 1)) : GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  monomial (SplitBC.longPermOf .sp c) (longCoeff F c)

theorem longMatrix_isReversing (c : Cuts (m + 1)) :
    IsReversing (SplitBC.cutLabel .sp c) (longMatrix F c) :=
  monomial_isReversing _ _ (lab_longPerm _ _)

omit [NeZero (2 : F)] in
theorem prod_signFix (c : Cuts (m + 1)) :
    ∏ y, signFix F c y =
      (-1) ^ (Finset.univ.filter fun x : Coord m => SplitBC.cutLabel .sp c x < 0).card *
        if SplitBC.cutLabel .sp c (mid' m) = 0 then
          (-1) ^ (Finset.univ.filter fun x : Coord m => SplitBC.cutLabel .sp c x < 0).card
        else 1 := by
  unfold signFix
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one, Finset.prod_eq_single (mid' m)]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

theorem det_longMatrix (c : Cuts (m + 1)) :
    (longMatrix F c : Matrix (Coord m) (Coord m) F).det = ((∏ y, signFix F c y : Fˣ) : F) := by
  have h := SplitBC.det_long (b := .sp) (F := F) c
  rw [SplitBC.long, det_monomial] at h
  rw [longMatrix, det_monomial, Units.coe_prod]
  simp only [longCoeff, Units.val_mul, Finset.prod_mul_distrib]
  rw [← mul_assoc, h, one_mul]

theorem det_longMatrix_widen (c : Cuts m) :
    (longMatrix F c.widen : Matrix (Coord m) (Coord m) F).det = 1 := by
  rw [det_longMatrix, prod_signFix, cutLabel_widen_mid', ite_eq_left_of_eq_true _ _ (eq_true rfl),
    ← pow_add, ← two_mul,
    pow_mul]
  simp

theorem det_longMatrix_finish (c : Cuts m) :
    (longMatrix F c.finish : Matrix (Coord m) (Coord m) F).det = (-1) ^ (m + 1) := by
  rw [det_longMatrix, prod_signFix, ite_eq_right_of_eq_false _ _ (eq_false (cutLabel_finish_ne_zero c _)),
    card_neg_finish]
  simp

omit [NeZero (2 : F)] in
theorem signFix_of_ne_zero {c : Cuts (m + 1)} {y : Coord m}
    (h : SplitBC.cutLabel .sp c y ≠ 0) :
    signFix F c y = if SplitBC.cutLabel .sp c y < 0 then -1 else 1 := by
  unfold signFix
  have h' : ¬ (y = mid' m ∧ SplitBC.cutLabel .sp c y = 0) := fun e => h e.2
  rw [ite_eq_right_of_eq_false _ _ (eq_false h'), mul_one]

theorem longCoeff_mul_rev (c : Cuts (m + 1)) (y : Coord m)
    (hy : SplitBC.cutLabel .sp c y ≠ 0) :
    (longCoeff F c y : F) * longCoeff F c y.rev = 1 := by
  have h := SplitBC.longCoeff_mul_rev (F := F) c y hy
  have hr : SplitBC.cutLabel .sp c y.rev = -SplitBC.cutLabel .sp c y :=
    SplitBC.cutLabel_isSelfDual c y
  have hy' : SplitBC.cutLabel .sp c y.rev ≠ 0 := by omega
  simp only [SplitBC.pinSign, ↓reduceIte, Units.val_one] at h
  simp only [longCoeff, Units.val_mul, signFix_of_ne_zero hy, signFix_of_ne_zero hy']
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have h1 : ¬ SplitBC.cutLabel .sp c y.rev < 0 := by omega
    simp only [hneg, h1, ↓reduceIte, Units.val_neg, Units.val_one, mul_one]
    linear_combination -h
  · have h1 : ¬ SplitBC.cutLabel .sp c y < 0 := by omega
    have h2 : SplitBC.cutLabel .sp c y.rev < 0 := by omega
    simp only [h1, h2, ↓reduceIte, Units.val_neg, Units.val_one, mul_one]
    linear_combination -h

theorem longCoeff_of_zero {c : Cuts (m + 1)} {y : Coord m}
    (h : SplitBC.cutLabel .sp c y = 0) :
    (longCoeff F c y : F) =
      (-1) ^ (Finset.univ.filter fun x : Coord m => SplitBC.cutLabel .sp c x < 0).card *
        if y = mid' m then
          (-1) ^ (Finset.univ.filter fun x : Coord m => SplitBC.cutLabel .sp c x < 0).card
        else 1 := by
  have h1 : ¬ SplitBC.cutLabel .sp c y < 0 := by omega
  have h2 : ¬ 0 < SplitBC.cutLabel .sp c y := by omega
  simp only [longCoeff, signFix, SplitBC.longCoeff, h1, h2, ↓reduceIte, Units.val_mul,
    one_mul]
  simp only [h, and_true]
  split_ifs <;> simp

omit [NeZero (2 : F)] in
theorem neg_one_pow_mul_self (k : ℕ) : ((-1 : F) ^ k) * (-1) ^ k = 1 := by
  rw [← mul_pow]
  simp

theorem longPerm_pairPerm (c : Cuts m) (y : Coord m) :
    SplitBC.longPermOf .sp c.widen (pairPerm m y) =
      pairPerm m (SplitBC.longPermOf .sp c.widen y) := by
  by_cases h0 : SplitBC.cutLabel .sp c.widen y = 0
  · have h0' : SplitBC.cutLabel .sp c.widen (pairPerm m y) = 0 := by
      rw [pairPerm_label, h0, neg_zero]
    rw [(longPerm_eq_self_iff _ _ _).mpr h0', (longPerm_eq_self_iff _ _ _).mpr h0]
  · have hl : SplitBC.cutLabel .sp c.widen (SplitBC.longPermOf .sp c.widen y) =
        -SplitBC.cutLabel .sp c.widen y := lab_longPerm _ _ y
    have hσ : SplitBC.cutLabel .sp c.widen (SplitBC.longPermOf .sp c.widen y) ≠ 0 := by
      omega
    have hy : y ≠ mid m := fun e => h0 (by rw [e]; exact cutLabel_widen_mid c)
    have hy' : y ≠ mid' m := fun e => h0 (by rw [e]; exact cutLabel_widen_mid' c)
    have hσy : SplitBC.longPermOf .sp c.widen y ≠ mid m :=
      fun e => hσ (by rw [e]; exact cutLabel_widen_mid c)
    have hσy' : SplitBC.longPermOf .sp c.widen y ≠ mid' m :=
      fun e => hσ (by rw [e]; exact cutLabel_widen_mid' c)
    rw [pairPerm_of_ne hy hy', pairPerm_of_ne hσy hσy', longPerm_rev]

theorem gramCoeff_of_ne (d : Fˣ) {y : Coord m} (h : y ≠ mid m) (h' : y ≠ mid' m) :
    gramCoeff m d y = 1 := by
  simp only [gramCoeff, h, h', ↓reduceIte]

/-- Without wing, the long matrix preserves the rational form. -/
theorem twist_longMatrix_widen (d : Fˣ) (c : Cuts m) :
    SelfDualBlocks.twist (gramUnit m d) (longMatrix F c.widen) = longMatrix F c.widen := by
  apply twist_monomial _ _ _ _ (fun y => longPerm_pairPerm c y)
  intro y
  by_cases h0 : SplitBC.cutLabel .sp c.widen y = 0
  · rw [(longPerm_eq_self_iff _ _ _).mpr h0]
    have hp : SplitBC.cutLabel .sp c.widen (pairPerm m y) = 0 := by
      rw [pairPerm_label, h0, neg_zero]
    suffices hs : (longCoeff F c.widen (pairPerm m y) : F) * longCoeff F c.widen y = 1 by
      rw [hs, one_mul]
    rw [longCoeff_of_zero hp, longCoeff_of_zero h0]
    by_cases hm : y = mid m
    · rw [hm, pairPerm_mid]
      simp only [(mid_ne_mid' m), ↓reduceIte, mul_one]
      exact neg_one_pow_mul_self _
    by_cases hm' : y = mid' m
    · rw [hm', pairPerm_mid']
      simp only [↓reduceIte, neg_one_pow_mul_self, one_mul]
    · have hr : pairPerm m y ≠ mid' m := by
        rw [pairPerm_of_ne hm hm']
        intro e
        apply hm
        rw [← Fin.rev_rev y, e, rev_mid']
      simp only [hr, hm', ↓reduceIte, mul_one]
      exact neg_one_pow_mul_self _
  · have hy : y ≠ mid m := fun e => h0 (by rw [e]; exact cutLabel_widen_mid c)
    have hy' : y ≠ mid' m := fun e => h0 (by rw [e]; exact cutLabel_widen_mid' c)
    have hl : SplitBC.cutLabel .sp c.widen (SplitBC.longPermOf .sp c.widen y) =
        -SplitBC.cutLabel .sp c.widen y := lab_longPerm _ _ y
    have hσ : SplitBC.cutLabel .sp c.widen (SplitBC.longPermOf .sp c.widen y) ≠ 0 := by
      omega
    have hσy : SplitBC.longPermOf .sp c.widen y ≠ mid m :=
      fun e => hσ (by rw [e]; exact cutLabel_widen_mid c)
    have hσy' : SplitBC.longPermOf .sp c.widen y ≠ mid' m :=
      fun e => hσ (by rw [e]; exact cutLabel_widen_mid' c)
    rw [gramCoeff_of_ne d hσy hσy', gramCoeff_of_ne d hy hy', pairPerm_of_ne hy hy',
      mul_comm (longCoeff F c.widen y.rev : F) (longCoeff F c.widen y : F),
      longCoeff_mul_rev _ _ h0]
    simp

/-- In split coordinates, the long matrix of a completed flag preserves the split form. -/
theorem twist_longMatrix_finish (c : Cuts m) :
    SelfDualBlocks.twist (splitGram m) (longMatrix F c.finish) = longMatrix F c.finish := by
  apply twist_monomial _ _ _ _ (fun y => longPerm_rev _ _ y)
  intro y
  rw [Fin.revPerm_apply, mul_comm (longCoeff F c.finish y.rev : F) (longCoeff F c.finish y : F),
    longCoeff_mul_rev _ _ (cutLabel_finish_ne_zero c y)]
  simp

variable (m) in
/-- The exchange of the two isotropic axes of a wing. -/
def swapMatrix : GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  monomial (Equiv.swap (mid m) (mid' m)) 1

omit [NeZero (2 : F)] in
theorem swap_rev (y : Coord m) :
    Equiv.swap (mid m) (mid' m) y.rev = (Equiv.swap (mid m) (mid' m) y).rev := by
  by_cases h : y = mid m
  · rw [h, rev_mid, Equiv.swap_apply_right, Equiv.swap_apply_left, rev_mid']
  by_cases h' : y = mid' m
  · rw [h', rev_mid', Equiv.swap_apply_left, Equiv.swap_apply_right, rev_mid]
  have hry : y.rev ≠ mid m := fun e => h' (by rw [← Fin.rev_rev y, e, rev_mid])
  have hry' : y.rev ≠ mid' m := fun e => h (by rw [← Fin.rev_rev y, e, rev_mid'])
  rw [Equiv.swap_apply_of_ne_of_ne h h', Equiv.swap_apply_of_ne_of_ne hry hry']

omit [NeZero (2 : F)] in
theorem twist_swapMatrix :
    SelfDualBlocks.twist (splitGram m) (swapMatrix m : GeneralLinear _ F) = swapMatrix m :=
  twist_monomial _ _ _ _ (fun y => swap_rev y) (fun y => by simp)

omit [NeZero (2 : F)] in
theorem det_swapMatrix :
    ((swapMatrix m : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F).det = -1 := by
  rw [swapMatrix, det_monomial, Equiv.Perm.sign_swap (mid_ne_mid' m)]
  simp

/-! ### Standard flags -/

variable {d : Fˣ}

omit [NeZero (2 : F)] in
theorem wing_ne_zero (r : {r : F // r ^ 2 = d.val}) : r.1 ≠ 0 := by
  intro h
  have h2 := r.2
  rw [h, zero_pow two_ne_zero] at h2
  exact d.ne_zero h2.symm

/-- The cuts of rank `m + 1` whose label shape describes the flag `s`: the cuts of `s` when
there is no wing, the completed cuts otherwise. -/
def cells (s : StandardFlag m d) : Cuts (m + 1) :=
  match s.wing with
  | none => s.cuts.widen
  | some _ => s.cuts.finish

/-- The coordinates in which the flag `s` is standard: the identity without wing, the wing
basis of `r` for a wing `r`. -/
def basis (s : StandardFlag m d) : GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  match s.wing with
  | none => 1
  | some r => wingBasis m r.1 (wing_ne_zero r)

/-- The exchange of the isotropic axes needed by the long element of a flag with wing in
even rank `m`, and the identity otherwise. -/
def turn (s : StandardFlag m d) : GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  match s.wing with
  | none => 1
  | some _ => if Even m then swapMatrix m else 1

/-- The Gram matrix of the form in the coordinates `basis s`. -/
def flagGram (s : StandardFlag m d) : GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  match s.wing with
  | none => gramUnit m d
  | some _ => splitGram m

/-- The Gram matrix of the form in the coordinates of the basis `Q`. -/
def transportedGram (d : Fˣ) (Q : GeneralLinear (SplitBC.size .sp (m + 1)) F) :
    GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  (inverseTranspose _ F Q)⁻¹ * gramUnit m d * Q

theorem mem_conj_points_iff (Q x : GeneralLinear (SplitBC.size .sp (m + 1)) F) :
    x ∈ Aubert.General.conjugateSubgroup Q⁻¹ (points m d) ↔
      SelfDualBlocks.twist (transportedGram d Q) x = x ∧ x ∈ determinant.ker := by
  rw [Aubert.General.mem_conjugateSubgroup, inv_inv, conj_mem_points_iff]
  rfl

theorem transportedGram_mul (Q T : GeneralLinear (SplitBC.size .sp (m + 1)) F) :
    transportedGram d (Q * T) = (inverseTranspose _ F T)⁻¹ * transportedGram d Q * T := by
  simp only [transportedGram, map_mul, mul_inv_rev, mul_assoc]

theorem transportedGram_basis (s : StandardFlag m d) :
    transportedGram d (basis s) = flagGram s := by
  rcases s with ⟨c, _ | r⟩
  · simp [transportedGram, basis, flagGram]
  · exact wingBasis_twist_form (wing_ne_zero r) r.2

omit [NeZero (2 : F)] in
theorem splitGram_swap :
    (inverseTranspose _ F (swapMatrix m))⁻¹ * splitGram m * swapMatrix m =
      (splitGram m : GeneralLinear _ F) := by
  have h := (twist_eq_self_iff (splitGram m) (swapMatrix m : GeneralLinear _ F)).mp
    twist_swapMatrix
  apply Units.ext
  rw [← map_inv, Units.val_mul, Units.val_mul, inverseTranspose_coe, inv_inv]
  exact h

theorem transportedGram_target (s : StandardFlag m d) :
    transportedGram d (basis s * turn s) = flagGram s := by
  rw [transportedGram_mul, transportedGram_basis]
  rcases s with ⟨c, _ | r⟩
  · simp [turn]
  · simp only [turn, flagGram]
    split_ifs
    · exact splitGram_swap
    · simp

theorem flagGram_isReversing (s : StandardFlag m d) :
    IsReversing (SplitBC.cutLabel .sp (cells s)) (flagGram s) := by
  rcases s with ⟨c, _ | r⟩
  · exact monomial_isReversing _ _ (pairPerm_label c)
  · exact monomial_isReversing _ _ (splitGram_label c.finish)

/-- In any coordinates transforming the form into `flagGram s`, the matrix model is the fixed
point group of the label shape of `s`. -/
theorem isFormGroup_of (s : StandardFlag m d) (Q : GeneralLinear (SplitBC.size .sp (m + 1)) F)
    (hQ : transportedGram d Q = flagGram s) :
    IsFormGroup (SplitBC.cutLabel .sp (cells s)) (flagGram s)
      (Aubert.General.conjugateSubgroup Q⁻¹ (points m d)) determinant.ker where
  monotone := SplitBC.cutLabel_monotone _
  reversing := flagGram_isReversing s
  mem_iff x := by rw [mem_conj_points_iff, hQ]
  unipotent_le := unipotentSubgroup_le_ker_det (SplitBC.cutLabel_monotone _)
  opposite_le := oppositeUnipotentSubgroup_le_ker_det (SplitBC.cutLabel_monotone _)

omit [NeZero (2 : F)] in
theorem factorClosed_conj {H : Type*} [Group H] {G A B : Subgroup H} (g : H)
    (h : GenericIntertwining.CellCriteria.FactorClosed (Aubert.General.conjugateSubgroup g⁻¹ G) A B) :
    GenericIntertwining.CellCriteria.FactorClosed G (Aubert.General.conjugateSubgroup g A)
      (Aubert.General.conjugateSubgroup g B) := by
  intro a ha b hb hab
  rw [Aubert.General.mem_conjugateSubgroup] at ha hb
  have hab' : g⁻¹ * a * g * (g⁻¹ * b * g) ∈ Aubert.General.conjugateSubgroup g⁻¹ G := by
    rw [Aubert.General.mem_conjugateSubgroup, inv_inv]
    convert hab using 1
    group
  have := h _ ha _ hb hab'
  rw [Aubert.General.mem_conjugateSubgroup, inv_inv] at this
  convert this using 1
  group

/-- The block subgroups of the label shape of `s`, conjugated by `basis s`, restrict to a
semidirect decomposition of the parabolic subgroup of the matrix model. -/
theorem semidirect (s : StandardFlag m d) :
    Aubert.General.IsSemidirectDecomposition
      ((Aubert.General.conjugateSubgroup (basis s)
        ((shape (SplitBC.cutLabel .sp (cells s))).parabolic F)).comap (points m d).subtype)
      ((Aubert.General.conjugateSubgroup (basis s)
        ((shape (SplitBC.cutLabel .sp (cells s))).leviSubgroup F)).comap (points m d).subtype)
      ((Aubert.General.conjugateSubgroup (basis s)
        ((shape (SplitBC.cutLabel .sp (cells s))).unipotentSubgroup F)).comap
          (points m d).subtype) := by
  let _ : TopologicalSpace (GeneralLinear (SplitBC.size .sp (m + 1)) F) := ⊥
  have _ : DiscreteTopology (GeneralLinear (SplitBC.size .sp (m + 1)) F) := ⟨rfl⟩
  exact GenericIntertwining.CellCriteria.semidirect_comap
    ((shape (SplitBC.cutLabel .sp (cells s))).generalSemidirectDecomposition.conjugate (basis s))
    (factorClosed_conj (basis s) (isFormGroup_of s _ (transportedGram_basis s)).factorClosed_levi)

/-! ### The long element -/

/-- The long representative of `w₀ w₀^M` for the flag `s`. -/
def long (s : StandardFlag m d) : GeneralLinear (SplitBC.size .sp (m + 1)) F :=
  basis s * (turn s * longMatrix F (cells s)) * (basis s)⁻¹

theorem long_eq (s : StandardFlag m d) :
    long s = (basis s * turn s) * longMatrix F (cells s) * (basis s)⁻¹ := by
  simp only [long, mul_assoc]

theorem twist_turn (s : StandardFlag m d) :
    SelfDualBlocks.twist (flagGram s) (turn s) = turn s := by
  rcases s with ⟨c, _ | r⟩
  · simp [turn]
  · simp only [turn, flagGram]
    split_ifs
    · exact twist_swapMatrix
    · simp

theorem twist_longMatrix (s : StandardFlag m d) :
    SelfDualBlocks.twist (flagGram s) (longMatrix F (cells s)) = longMatrix F (cells s) := by
  rcases s with ⟨c, _ | r⟩
  · exact twist_longMatrix_widen d c
  · exact twist_longMatrix_finish c

theorem det_turn_mul_longMatrix (s : StandardFlag m d) :
    ((turn s * longMatrix F (cells s) : GeneralLinear _ F) :
      Matrix (Coord m) (Coord m) F).det = 1 := by
  rw [Units.val_mul, Matrix.det_mul]
  rcases s with ⟨c, _ | r⟩
  · simp only [turn, cells]
    rw [det_longMatrix_widen]
    simp
  · simp only [turn, cells]
    rw [det_longMatrix_finish]
    split_ifs with hm
    · rw [det_swapMatrix, pow_succ, hm.neg_one_pow]
      ring
    · rw [Units.val_one, Matrix.det_one, one_mul, (Nat.not_even_iff_odd.mp hm).add_one.neg_one_pow]

/-- The long representative lies in the matrix model. -/
theorem long_mem_points (s : StandardFlag m d) : long s ∈ points m d := by
  rw [long, conj_mem_points_iff]
  change SelfDualBlocks.twist (transportedGram d (basis s)) _ = _ ∧ _
  rw [transportedGram_basis, map_mul, twist_turn, twist_longMatrix]
  refine ⟨rfl, ?_⟩
  rw [MonoidHom.mem_ker]
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, det_turn_mul_longMatrix]
  rfl

/-! ### Matrices supported on the diagonal and the binary plane -/

/-- The nonzero entries of `Q` lie on the diagonal or in the binary plane block. -/
def IsMiddleBlock (Q : Matrix (Coord m) (Coord m) F) : Prop :=
  ∀ i k, Q i k ≠ 0 →
    (i : ℕ) = k ∨ (((i : ℕ) = m ∨ (i : ℕ) = m + 1) ∧ ((k : ℕ) = m ∨ (k : ℕ) = m + 1))

omit [NeZero (2 : F)] in
theorem isMiddleBlock_one : IsMiddleBlock (1 : Matrix (Coord m) (Coord m) F) := by
  intro i k h
  left
  by_contra hc
  exact h (Matrix.one_apply_ne fun e => hc (congrArg Fin.val e))

omit [NeZero (2 : F)] in
theorem isMiddleBlock_mul {Q Q' : Matrix (Coord m) (Coord m) F} (hQ : IsMiddleBlock Q)
    (hQ' : IsMiddleBlock Q') : IsMiddleBlock (Q * Q') := by
  intro i k h
  rw [Matrix.mul_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hQ i a (left_ne_zero_of_mul ha)
  have h2 := hQ' a k (right_ne_zero_of_mul ha)
  omega

omit [NeZero (2 : F)] in
/-- A linear map fixing every coordinate off the binary plane and preserving vectors supported
off the binary plane has a middle block matrix. -/
theorem isMiddleBlock_toMatrix' (f : (Coord m → F) →ₗ[F] (Coord m → F))
    (hoff : ∀ v y, y ≠ mid m → y ≠ mid' m → f v y = v y)
    (hmid : ∀ v, v (mid m) = 0 → v (mid' m) = 0 → f v (mid m) = 0 ∧ f v (mid' m) = 0) :
    IsMiddleBlock (LinearMap.toMatrix' f) := by
  intro i k h
  rw [LinearMap.toMatrix'_apply] at h
  have hv : ∀ x, x ≠ k → (Pi.single k (1 : F) : Coord m → F) x = 0 := fun x hx => by
    simp [hx]
  by_cases hi : i = mid m ∨ i = mid' m
  · by_cases hk : k = mid m ∨ k = mid' m
    · right
      rcases hi with rfl | rfl <;> rcases hk with rfl | rfl <;> simp [val_mid, val_mid']
    · simp only [not_or] at hk
      have := hmid _ (hv _ (Ne.symm hk.1)) (hv _ (Ne.symm hk.2))
      rcases hi with rfl | rfl
      · exact absurd this.1 h
      · exact absurd this.2 h
  · simp only [not_or] at hi
    rw [hoff _ _ hi.1 hi.2] at h
    left
    by_contra hc
    exact h (hv _ fun e => hc (congrArg Fin.val e))

theorem isMiddleBlock_wingBasis (r : F) (hr : r ≠ 0) :
    IsMiddleBlock (wingBasis m r hr : Matrix (Coord m) (Coord m) F) :=
  isMiddleBlock_toMatrix' _ (fun v y hy hy' => by simp [wingMap_apply, hy, hy'])
    (fun v h h' => by simp [wingMap_apply, h, h', (mid_ne_mid' m).symm])

theorem isMiddleBlock_wingBasis_inv (r : F) (hr : r ≠ 0) :
    IsMiddleBlock (((wingBasis m r hr)⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) :=
  isMiddleBlock_toMatrix' (wingInvMap m r) (fun v y hy hy' => by simp [wingInvMap_apply, hy, hy'])
    (fun v h h' => by simp [wingInvMap_apply, h, h', (mid_ne_mid' m).symm])

omit [NeZero (2 : F)] in
theorem swap_near (y : Coord m) :
    ((Equiv.swap (mid m) (mid' m) y : Coord m) : ℕ) = y ∨
      ((((Equiv.swap (mid m) (mid' m) y : Coord m) : ℕ) = m ∨
        ((Equiv.swap (mid m) (mid' m) y : Coord m) : ℕ) = m + 1) ∧
        ((y : ℕ) = m ∨ (y : ℕ) = m + 1)) := by
  by_cases h : y = mid m
  · subst h
    simp [val_mid, val_mid']
  by_cases h' : y = mid' m
  · subst h'
    simp [val_mid, val_mid']
  · left
    rw [Equiv.swap_apply_of_ne_of_ne h h']

omit [NeZero (2 : F)] in
theorem isMiddleBlock_swapMatrix :
    IsMiddleBlock ((swapMatrix m : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) := by
  intro i k h
  rw [swapMatrix, monomial_apply] at h
  split_ifs at h with hik
  · subst hik
    exact swap_near k
  · exact absurd rfl h

omit [NeZero (2 : F)] in
theorem isMiddleBlock_swapMatrix_inv :
    IsMiddleBlock (((swapMatrix m)⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) := by
  intro i k h
  rw [swapMatrix, monomial_inv_apply] at h
  split_ifs at h with hik
  · subst hik
    have := swap_near (m := m) i
    omega
  · exact absurd rfl h

theorem isMiddleBlock_basis_mul_turn (s : StandardFlag m d) :
    IsMiddleBlock ((basis s * turn s : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) ∧
      IsMiddleBlock (((basis s * turn s)⁻¹ : GeneralLinear _ F) :
        Matrix (Coord m) (Coord m) F) := by
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  rcases s with ⟨c, _ | r⟩
  · simp only [basis, turn, inv_one, Units.val_one]
    exact ⟨isMiddleBlock_mul isMiddleBlock_one isMiddleBlock_one,
      isMiddleBlock_mul isMiddleBlock_one isMiddleBlock_one⟩
  · simp only [basis, turn]
    split_ifs
    · exact ⟨isMiddleBlock_mul (isMiddleBlock_wingBasis _ _) isMiddleBlock_swapMatrix,
        isMiddleBlock_mul isMiddleBlock_swapMatrix_inv (isMiddleBlock_wingBasis_inv _ _)⟩
    · simp only [inv_one, Units.val_one]
      exact ⟨isMiddleBlock_mul (isMiddleBlock_wingBasis _ _) isMiddleBlock_one,
        isMiddleBlock_mul isMiddleBlock_one (isMiddleBlock_wingBasis_inv _ _)⟩

omit [NeZero (2 : F)] in
/-- Conjugation by middle block matrices preserves the strictly upper triangular matrices
vanishing at the binary plane entry `(m, m + 1)`. -/
theorem support_conj {Q Z Q' : Matrix (Coord m) (Coord m) F} (hQ : IsMiddleBlock Q)
    (hQ' : IsMiddleBlock Q')
    (hZ : ∀ a b, Z a b ≠ 0 → (a : ℕ) < b ∧ ¬((a : ℕ) = m ∧ (b : ℕ) = m + 1))
    (k l : Coord m) (h : (Q * Z * Q') k l ≠ 0) :
    (k : ℕ) < l ∧ ¬((k : ℕ) = m ∧ (l : ℕ) = m + 1) := by
  rw [Matrix.mul_apply] at h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.mul_apply, Finset.sum_mul] at hb
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have h1 := hQ k a (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
  have h2 := hZ a b (right_ne_zero_of_mul (left_ne_zero_of_mul ha))
  have h3 := hQ' b l (right_ne_zero_of_mul ha)
  omega

omit [NeZero (2 : F)] in
/-- Conjugating an upper unipotent matrix with vanishing binary plane entry by a middle block
matrix gives an upper unipotent matrix. -/
theorem conj_mem_upperUnipotent {y Q : GeneralLinear (SplitBC.size .sp (m + 1)) F}
    (hy : y ∈ upperUnipotent _ F)
    (hmid : (y : Matrix (Coord m) (Coord m) F) (mid m) (mid' m) = 0)
    (hQ : IsMiddleBlock (Q : Matrix (Coord m) (Coord m) F))
    (hQ' : IsMiddleBlock ((Q⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F)) :
    Q * y * Q⁻¹ ∈ upperUnipotent _ F := by
  set Z : Matrix (Coord m) (Coord m) F := (y : Matrix (Coord m) (Coord m) F) - 1 with hZdef
  have hZ : ∀ a b, Z a b ≠ 0 → (a : ℕ) < b ∧ ¬((a : ℕ) = m ∧ (b : ℕ) = m + 1) := by
    intro a b hab
    by_contra hc
    apply hab
    rw [hZdef, Matrix.sub_apply]
    rcases lt_trichotomy (a : ℕ) b with h | h | h
    · have ha : a = mid m := Fin.ext (by rw [val_mid]; omega)
      have hb : b = mid' m := Fin.ext (by rw [val_mid']; omega)
      rw [ha, hb, hmid, Matrix.one_apply_ne (mid_ne_mid' m), sub_zero]
    · have : a = b := Fin.ext h
      subst this
      rw [hy.2 a, Matrix.one_apply_eq, sub_self]
    · rw [hy.1 (show b < a from h), Matrix.one_apply_ne fun e => by rw [e] at h; omega,
        sub_zero]
  have hexp : ((Q * y * Q⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) =
      1 + (Q : Matrix (Coord m) (Coord m) F) * Z * ((Q⁻¹ : GeneralLinear _ F) :
        Matrix (Coord m) (Coord m) F) := by
    rw [hZdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.val_mul, Units.val_mul,
      ← Units.val_mul Q Q⁻¹, mul_inv_cancel, Units.val_one]
    abel
  have hsupp := support_conj hQ hQ' hZ
  refine ⟨fun k l hlk => ?_, fun k => ?_⟩
  · change ((Q * y * Q⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) k l = 0
    have hkl : k ≠ l := fun e => by rw [e] at hlk; exact lt_irrefl _ hlk
    rw [hexp, Matrix.add_apply, Matrix.one_apply_ne hkl, zero_add]
    by_contra hc
    have := hsupp k l hc
    have : (l : ℕ) < k := hlk
    omega
  · change ((Q * y * Q⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) k k = 1
    rw [hexp, Matrix.add_apply, Matrix.one_apply_eq]
    by_contra hc
    have := hsupp k k fun e => hc (by rw [e, add_zero])
    omega

/-- An upper unipotent element of the split form group vanishes at the binary plane entry
`(m, m + 1)`. -/
theorem mid_entry_eq_zero {y : GeneralLinear (SplitBC.size .sp (m + 1)) F}
    (hy : y ∈ upperUnipotent _ F) (hform : SelfDualBlocks.twist (splitGram m) y = y) :
    (y : Matrix (Coord m) (Coord m) F) (mid m) (mid' m) = 0 := by
  have h := congrFun (congrFun ((twist_eq_self_iff _ _).mp hform) (mid' m)) (mid' m)
  have hne : mid' m ≠ Fin.revPerm (mid' m) := by
    rw [Fin.revPerm_apply, rev_mid']; exact (mid_ne_mid' m).symm
  rw [splitGram, transpose_mul_monomial_mul_apply, monomial_apply] at h
  simp only [hne, ↓reduceIte] at h
  rw [Finset.sum_eq_add_of_mem (mid m) (mid' m) (Finset.mem_univ _) (Finset.mem_univ _)
      (mid_ne_mid' m)] at h
  · rw [Fin.revPerm_apply, Fin.revPerm_apply, rev_mid, rev_mid', hy.2 (mid' m)] at h
    simp only [Pi.one_apply, Units.val_one, mul_one, one_mul] at h
    have h2 : (2 : F) * (y : Matrix (Coord m) (Coord m) F) (mid m) (mid' m) = 0 := by
      rw [two_mul]; exact h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · intro l _ hl
    have hl' : (l : ℕ) ≠ m ∧ (l : ℕ) ≠ m + 1 :=
      ⟨fun e => hl.1 (Fin.ext e), fun e => hl.2 (Fin.ext e)⟩
    rcases lt_or_gt_of_ne hl'.1 with hlt | hgt
    · have : (y : Matrix (Coord m) (Coord m) F) (Fin.revPerm l) (mid' m) = 0 := by
        apply hy.1
        change ((mid' m : Coord m) : ℕ) < ((l.rev : Coord m) : ℕ)
        rw [Fin.val_rev, val_mid']
        simp only [SplitBC.size]
        omega
      rw [this, zero_mul, zero_mul]
    · have : (y : Matrix (Coord m) (Coord m) F) l (mid' m) = 0 := by
        apply hy.1
        change ((mid' m : Coord m) : ℕ) < (l : ℕ)
        rw [val_mid']
        omega
      rw [this, mul_zero]

/-- If the transport of `n ∈ points m d` to the coordinates `basis s * turn s` lies in the
unipotent radical of the label shape of `s`, then `n` is upper unipotent. -/
theorem mem_upperUnipotent_of_conj (s : StandardFlag m d)
    {n : GeneralLinear (SplitBC.size .sp (m + 1)) F} (hn : n ∈ points m d)
    (h : (basis s * turn s)⁻¹ * n * (basis s * turn s) ∈
      (shape (SplitBC.cutLabel .sp (cells s))).unipotentSubgroup F) :
    n ∈ upperUnipotent _ F := by
  have hy := SplitBC.unipotentSubgroup_le_upperUnipotent (SplitBC.cutLabel_monotone _) h
  have hQ := isMiddleBlock_basis_mul_turn s
  have hmem : (basis s * turn s)⁻¹ * n * (basis s * turn s) ∈
      Aubert.General.conjugateSubgroup (basis s * turn s)⁻¹ (points m d) := by
    rw [Aubert.General.mem_conjugateSubgroup, inv_inv]
    convert hn using 1
    group
  rw [mem_conj_points_iff, transportedGram_target] at hmem
  have hmid : (((basis s * turn s)⁻¹ * n * (basis s * turn s) : GeneralLinear _ F) :
      Matrix (Coord m) (Coord m) F) (mid m) (mid' m) = 0 := by
    rcases s with ⟨c, _ | r⟩
    · rw [mem_unipotentSubgroup_iff F (SplitBC.cutLabel_monotone _)] at h
      rw [h.2 _ _ (by rw [cells, cutLabel_widen_mid, cutLabel_widen_mid']),
        Matrix.one_apply_ne (mid_ne_mid' m)]
    · exact mid_entry_eq_zero hy hmem.1
  have := conj_mem_upperUnipotent hy hmid hQ.1 hQ.2
  convert this using 1
  group

/-! ### The maximal unipotent subgroup and the Whittaker character -/

variable (m d) in
/-- The upper unipotent elements of the matrix model: the unipotent radical of the Borel
subgroup stabilizing the isotropic flag spanned by the first coordinate vectors. -/
def unipotent : Subgroup (points m d) :=
  (upperUnipotent _ F).comap (points m d).subtype

/-- The entry `(k, k + 1)` of an upper unipotent matrix of size `D`. -/
def adjacent (D k : ℕ) (hk : k + 1 < D) : upperUnipotent D F →* Multiplicative F :=
  match D with
  | 0 => by omega
  | _ + 1 => UpperUnipotent.adjacentEntry ⟨k, by omega⟩

variable (d) in
/-- The entry `(i, i + 1)` of an element of `unipotent m d`, for `i < m`; for `i = m - 1` it is
the entry in the first coordinate `m` of the binary plane. -/
def coordinate (i : Fin m) : unipotent m d →* Multiplicative F :=
  (adjacent (SplitBC.size .sp (m + 1)) i.val (by simp only [SplitBC.size]; omega)).comp
    ((points m d).subtype.subgroupComap (upperUnipotent _ F))

variable (m d) in
/-- The Whittaker character `u ↦ ψ(u_{0,1} + ⋯ + u_{m-1,m})` of `unipotent m d`. -/
def whittaker (ψ : AddChar F ℂ) : unipotent m d →* ℂˣ :=
  ψ.toMonoidHom.toHomUnits.comp (∏ i : Fin m, coordinate d i)

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
