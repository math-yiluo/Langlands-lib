import Langlands.Endoscopy.Tempered.SplitBCSignedLiftStatement

/-! # Signed block lifts in split `Sp_{2n}` and `SO_{2n+1}`

A monomial matrix in the Levi coordinates `SplitBC.LeviBlocks.Coord` realizes each
width-preserving signed permutation of the general linear blocks of a standard Levi
subgroup. Its inverse, rescaled by a sign so that its determinant is one, is the
representative of the lift.
-/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining SplitBC SplitBC.LeviBlocks SelfDualBlocks
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints

universe u

namespace SplitBCSignedLift

/-! ### Entries of transported and twisted matrices -/

section Twist

variable {F : Type u} [Field F]

/-- Entries of an invertible matrix transported along an equality of sizes. -/
theorem cast_apply {m m' : ℕ} (h : m = m') (A : GeneralLinear m F) (i j : Fin m') :
    ((cast (congrArg (fun k => GeneralLinear k F) h) A : GeneralLinear m' F) :
      Matrix (Fin m') (Fin m') F) i j =
        (A : Matrix (Fin m) (Fin m) F) (Fin.cast h.symm i) (Fin.cast h.symm j) := by
  subst h
  rfl

/-- Transport along an equality of sizes commutes with inversion. -/
theorem cast_inv {m m' : ℕ} (h : m = m') (A : GeneralLinear m F) :
    (cast (congrArg (fun k => GeneralLinear k F) h) A)⁻¹ =
      cast (congrArg (fun k => GeneralLinear k F) h) A⁻¹ := by
  subst h
  rfl

/-- Entries of the pinned inverse transpose `J' (g⁻¹)ᵀ J'⁻¹`, where
`J'_{i, rev i} = (-1)^i`. -/
theorem twist_apply_apply {m : ℕ} (g : GeneralLinear m F) (i j : Fin m) :
    ((Shimura.KottwitzDual.twist m F g : GeneralLinear m F) : Matrix (Fin m) (Fin m) F) i j =
      (-1) ^ (i : ℕ) * ((g⁻¹ : GeneralLinear m F) : Matrix (Fin m) (Fin m) F) j.rev i.rev *
        (-1) ^ (j : ℕ) := by
  have hJ : (((Shimura.KottwitzDual.signedAntidiagonalUnit m F)⁻¹ : GeneralLinear m F) :
      Matrix (Fin m) (Fin m) F) = (Shimura.KottwitzDual.signedAntidiagonal m F)ᵀ := rfl
  rw [Shimura.KottwitzDual.twist_apply, Units.val_mul, Units.val_mul, hJ, Matrix.mul_apply,
    Finset.sum_eq_single j.rev, Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp [Shimura.KottwitzDual.signedAntidiagonalUnit, Shimura.KottwitzDual.signedAntidiagonal]
  · intro p _ hp
    simp [Shimura.KottwitzDual.signedAntidiagonalUnit, Shimura.KottwitzDual.signedAntidiagonal, hp]
  · simp
  · intro q _ hq
    simp [Shimura.KottwitzDual.signedAntidiagonal, hq]
  · simp

end Twist

/-! ### The signed block action in coordinates -/

variable {n : ℕ} {c : EvenOrthogonal.Cuts n} (D : SignedBlocks c.width)

section Action

variable {F : Type u} [Field F]

theorem read_apply (a : c.Blocks F) (k : c.ends) (i j : Fin (c.width k)) :
    ((D.read a k : GeneralLinear (c.width k) F) : Matrix (Fin (c.width k)) (Fin (c.width k)) F)
        i j =
      (a (D.perm k) : Matrix (Fin (c.width (D.perm k))) (Fin (c.width (D.perm k))) F)
        (Fin.cast (D.size k).symm i) (Fin.cast (D.size k).symm j) :=
  cast_apply (D.size k) (a (D.perm k)) i j

theorem read_inv (a : c.Blocks F) (k : c.ends) : (D.read a k)⁻¹ = D.read a⁻¹ k :=
  cast_inv (D.size k) (a (D.perm k))

theorem act_of_eq_zero (a : c.Blocks F) {k : c.ends} (he : D.sign k = 0) :
    D.act a k = D.read a k := by
  simp only [SignedBlocks.act, flipBy, he, ↓reduceIte]

theorem act_of_ne_zero (a : c.Blocks F) {k : c.ends} (he : D.sign k ≠ 0) :
    D.act a k = Shimura.KottwitzDual.twist (c.width k) F (D.read a k) := by
  simp only [SignedBlocks.act, flipBy, he, ↓reduceIte, glTwist_one]

theorem act_apply_of_eq_zero (a : c.Blocks F) {k : c.ends} (he : D.sign k = 0)
    (i j : Fin (c.width k)) :
    ((D.act a k : GeneralLinear (c.width k) F) : Matrix (Fin (c.width k)) (Fin (c.width k)) F)
        i j =
      (a (D.perm k) : Matrix (Fin (c.width (D.perm k))) (Fin (c.width (D.perm k))) F)
        (Fin.cast (D.size k).symm i) (Fin.cast (D.size k).symm j) := by
  rw [act_of_eq_zero D a he, read_apply]

theorem act_inv_apply_of_eq_zero (a : c.Blocks F) {k : c.ends} (he : D.sign k = 0)
    (i j : Fin (c.width k)) :
    (((D.act a k)⁻¹ : GeneralLinear (c.width k) F) :
        Matrix (Fin (c.width k)) (Fin (c.width k)) F) i j =
      (((a (D.perm k))⁻¹ : GeneralLinear (c.width (D.perm k)) F) :
        Matrix (Fin (c.width (D.perm k))) (Fin (c.width (D.perm k))) F)
        (Fin.cast (D.size k).symm i) (Fin.cast (D.size k).symm j) := by
  rw [act_of_eq_zero D a he, read_inv, read_apply]
  rfl

theorem act_apply_of_ne_zero (a : c.Blocks F) {k : c.ends} (he : D.sign k ≠ 0)
    (i j : Fin (c.width k)) :
    ((D.act a k : GeneralLinear (c.width k) F) : Matrix (Fin (c.width k)) (Fin (c.width k)) F)
        i j =
      (-1) ^ (i : ℕ) *
        (((a (D.perm k))⁻¹ : GeneralLinear (c.width (D.perm k)) F) :
          Matrix (Fin (c.width (D.perm k))) (Fin (c.width (D.perm k))) F)
          (Fin.cast (D.size k).symm j.rev) (Fin.cast (D.size k).symm i.rev) *
        (-1) ^ (j : ℕ) := by
  rw [act_of_ne_zero D a he, twist_apply_apply, read_inv, read_apply]
  rfl

theorem act_inv_apply_of_ne_zero (a : c.Blocks F) {k : c.ends} (he : D.sign k ≠ 0)
    (i j : Fin (c.width k)) :
    (((D.act a k)⁻¹ : GeneralLinear (c.width k) F) :
        Matrix (Fin (c.width k)) (Fin (c.width k)) F) i j =
      (-1) ^ (i : ℕ) *
        (a (D.perm k) : Matrix (Fin (c.width (D.perm k))) (Fin (c.width (D.perm k))) F)
          (Fin.cast (D.size k).symm j.rev) (Fin.cast (D.size k).symm i.rev) *
        (-1) ^ (j : ℕ) := by
  rw [act_of_ne_zero D a he, ← map_inv, twist_apply_apply, inv_inv, read_apply]

/-- Every family of blocks is the signed action of some family. -/
theorem act_surjective (a' : c.Blocks F) : ∃ a : c.Blocks F, D.act a = a' := by
  let f : c.Blocks F := fun k =>
    flipBy (glTwist (1 : F ≃ₐ[F] F) (c.width k) (one_mul 1)) (D.sign k) (a' k)
  have hw : ∀ j, c.width (D.perm.symm j) = c.width j := fun j =>
    (D.size (D.perm.symm j)).symm.trans (congrArg c.width (D.perm.apply_symm_apply j))
  let a : c.Blocks F := fun j => cast (congrArg (fun m => GeneralLinear m F) (hw j))
    (f (D.perm.symm j))
  refine ⟨a, funext fun k => ?_⟩
  have hread : D.read a k = f k := by
    apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans
      (congr_arg_heq f (D.perm.symm_apply_apply k)))
  simp only [SignedBlocks.act, hread, f, flipBy]
  split_ifs <;> simp [Shimura.KottwitzDual.twist_twist]

end Action

/-! ### The permutation of the Levi coordinates -/

/-- The cell of the block `D.perm k` read by the cell `⟨k, i⟩`. -/
def cellPerm : Cell c ≃ Cell c :=
  Equiv.sigmaCongr D.perm fun k => finCongr (D.size k).symm

theorem cellPerm_apply (k : c.ends) (i : Fin (c.width k)) :
    cellPerm D ⟨k, i⟩ = ⟨D.perm k, Fin.cast (D.size k).symm i⟩ := rfl

variable (b : Family)

/-- On a block with nonzero sign, exchange the block with its dual and reverse the order of
the coordinates. -/
def flipFun : Coord b c → Coord b c
  | .inl ⟨k, i⟩ => if D.sign k = 0 then .inl ⟨k, i⟩ else .inr (.inr ⟨k, i.rev⟩)
  | .inr (.inl x) => .inr (.inl x)
  | .inr (.inr ⟨k, i⟩) => if D.sign k = 0 then .inr (.inr ⟨k, i⟩) else .inl ⟨k, i.rev⟩

theorem flipFun_involutive : Function.Involutive (flipFun D b) := by
  rintro (⟨k, i⟩ | x | ⟨k, i⟩)
  · by_cases h : D.sign k = 0 <;> simp [flipFun, h]
  · rfl
  · by_cases h : D.sign k = 0 <;> simp [flipFun, h]

/-- The Levi coordinate read by each output coordinate. -/
def rho : Equiv.Perm (Coord b c) :=
  (flipFun_involutive D b).toPerm.trans
    (Equiv.sumCongr (cellPerm D) (Equiv.sumCongr (Equiv.refl _) (cellPerm D)))

theorem rho_inl (k : c.ends) (i : Fin (c.width k)) :
    rho D b (.inl ⟨k, i⟩) = if D.sign k = 0 then .inl ⟨D.perm k, Fin.cast (D.size k).symm i⟩
      else .inr (.inr ⟨D.perm k, Fin.cast (D.size k).symm i.rev⟩) := by
  by_cases h : D.sign k = 0 <;> simp [rho, flipFun, h, cellPerm_apply]

theorem rho_mid (x : Index b (n - c.last)) : rho D b (.inr (.inl x)) = .inr (.inl x) := rfl

theorem rho_inr (k : c.ends) (i : Fin (c.width k)) :
    rho D b (.inr (.inr ⟨k, i⟩)) =
      if D.sign k = 0 then .inr (.inr ⟨D.perm k, Fin.cast (D.size k).symm i⟩)
      else .inl ⟨D.perm k, Fin.cast (D.size k).symm i.rev⟩ := by
  by_cases h : D.sign k = 0 <;> simp [rho, flipFun, h, cellPerm_apply]

theorem rho_swap (u : Coord b c) : rho D b (cellSwap c u) = cellSwap c (rho D b u) := by
  rcases u with ⟨k, i⟩ | x | ⟨k, i⟩
  · by_cases h : D.sign k = 0 <;> simp [cellSwap, rho_inl, rho_inr, h]
  · rfl
  · by_cases h : D.sign k = 0 <;> simp [cellSwap, rho_inl, rho_inr, h]

/-- The permutation `rho` of the standard coordinates. -/
def perm : Equiv.Perm (Index b n) :=
  ((cellEquiv c).symm.trans (rho D b)).trans (cellEquiv c)

theorem perm_cellPos (u : Coord b c) : perm D b (cellPos c u) = cellPos c (rho D b u) := by
  simp only [perm, Equiv.trans_apply, cellEquiv_symm_cellPos, cellEquiv_apply]

/-! ### The coefficients -/

variable (F : Type u) [Field F]

/-- The symmetry of the form between a block and its dual: `-1` for `Sp` and `1` for odd
`SO`. -/
def formSign : Fˣ := if b = .sp then -1 else 1

theorem formSign_mul_self : (formSign b F : F) * formSign b F = 1 := by
  unfold formSign
  split_ifs <;> simp

/-- The coefficients of the monomial matrix, as a function of the output coordinate:
the signs of the antidiagonal `J'` on an exchanged block, times `formSign` on its dual. -/
def coeff : Coord b c → Fˣ
  | .inl ⟨k, i⟩ => if D.sign k = 0 then 1 else (-1) ^ (i : ℕ)
  | .inr (.inl _) => 1
  | .inr (.inr ⟨k, i⟩) => if D.sign k = 0 then 1 else formSign b F * (-1) ^ (i : ℕ)

theorem coeff_inl (k : c.ends) (i : Fin (c.width k)) :
    coeff D b F (.inl ⟨k, i⟩) = if D.sign k = 0 then 1 else (-1) ^ (i : ℕ) := rfl

theorem coeff_mid (x : Index b (n - c.last)) : coeff D b F (.inr (.inl x)) = 1 := rfl

theorem coeff_inr (k : c.ends) (i : Fin (c.width k)) :
    coeff D b F (.inr (.inr ⟨k, i⟩)) =
      if D.sign k = 0 then 1 else formSign b F * (-1) ^ (i : ℕ) := rfl

theorem gramSign_inl (s : Cell c) : gramSign b n F (cellPos c (.inl s)) = 1 :=
  gramSign_blockPos c F s.1 s.2

theorem gramSign_inr (s : Cell c) : gramSign b n F (cellPos c (.inr (.inr s))) = formSign b F :=
  gramSign_rev_blockPos c F s.1 s.2

/-- The form condition on the coefficients. -/
theorem coeff_form (u : Coord b c) :
    (coeff D b F u : F) * coeff D b F (cellSwap c u) *
        (gramSign b n F (cellPos c (rho D b u)) : F) = gramSign b n F (cellPos c u) := by
  have hss := formSign_mul_self b F
  rcases u with ⟨k, i⟩ | x | ⟨k, i⟩
  · by_cases he : D.sign k = 0
    · simp only [cellSwap, rho_inl, coeff_inl, coeff_inr, he, ↓reduceIte, gramSign_inl]
      simp
    · simp only [cellSwap, rho_inl, coeff_inl, coeff_inr, he, ↓reduceIte, gramSign_inl,
        gramSign_inr]
      push_cast
      rcases Nat.even_or_odd (i : ℕ) with hi | hi <;> simp only [hi.neg_one_pow] <;>
        linear_combination hss
  · simp [cellSwap, rho_mid, coeff_mid]
  · by_cases he : D.sign k = 0
    · simp only [cellSwap, rho_inr, coeff_inl, coeff_inr, he, ↓reduceIte, gramSign_inr]
      simp
    · simp only [cellSwap, rho_inr, coeff_inl, coeff_inr, he, ↓reduceIte, gramSign_inl,
        gramSign_inr]
      push_cast
      rcases Nat.even_or_odd (i : ℕ) with hi | hi <;> simp only [hi.neg_one_pow] <;> ring

/-! ### The conjugation identity in Levi coordinates -/

section Coordinates

variable {F}

theorem coordMatrix_inl_mid (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (s : Cell c) (y : Index b (n - c.last)) : coordMatrix b c a h (.inl s) (.inr (.inl y)) = 0 :=
  rfl

theorem coordMatrix_inl_inr (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (s t : Cell c) : coordMatrix b c a h (.inl s) (.inr (.inr t)) = 0 := rfl

theorem coordMatrix_mid_inl (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (x : Index b (n - c.last)) (t : Cell c) : coordMatrix b c a h (.inr (.inl x)) (.inl t) = 0 :=
  rfl

theorem coordMatrix_mid_inr (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (x : Index b (n - c.last)) (t : Cell c) :
    coordMatrix b c a h (.inr (.inl x)) (.inr (.inr t)) = 0 := rfl

theorem coordMatrix_inr_inl (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (s t : Cell c) : coordMatrix b c a h (.inr (.inr s)) (.inl t) = 0 := rfl

theorem coordMatrix_inr_mid (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (s : Cell c) (y : Index b (n - c.last)) :
    coordMatrix b c a h (.inr (.inr s)) (.inr (.inl y)) = 0 := rfl

theorem cellMatrix_ne (a : c.Blocks F) {k k' : c.ends} (hk : k ≠ k') (i : Fin (c.width k))
    (j : Fin (c.width k')) : cellMatrix c a ⟨k, i⟩ ⟨k', j⟩ = 0 :=
  cellMatrix_apply_ne c a hk

/-- The entrywise form of `leviHom (a, h) * V = V * leviHom (D.act a, h)`. -/
theorem coord_rho (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (z v : Coord b c) :
    coordMatrix b c a h (rho D b z) (rho D b v) * (coeff D b F v : F) =
      (coeff D b F z : F) * coordMatrix b c (D.act a) h z v := by
  rcases z with ⟨k, i⟩ | p | ⟨k, i⟩ <;> rcases v with ⟨k', j⟩ | q | ⟨k', j⟩
  · -- a block against a block
    by_cases hk : k = k'
    · subst hk
      by_cases he : D.sign k = 0
      · simp only [rho_inl, coeff_inl, he, ↓reduceIte, coordMatrix_inl, cellMatrix_apply_eq,
          act_apply_of_eq_zero D a he, Units.val_one, mul_one, one_mul]
      · simp only [rho_inl, coeff_inl, he, ↓reduceIte, coordMatrix_inl, coordMatrix_inr,
          cellMatrix_apply_eq, act_apply_of_ne_zero D a he, Pi.inv_apply]
        push_cast
        rcases Nat.even_or_odd (i : ℕ) with hi | hi <;> simp only [hi.neg_one_pow] <;> ring
    · have hσ : D.perm k ≠ D.perm k' := D.perm.injective.ne hk
      rw [coordMatrix_inl, cellMatrix_ne _ hk, mul_zero, rho_inl, rho_inl]
      split_ifs <;>
        simp [coordMatrix_inl, coordMatrix_inr, coordMatrix_inl_inr, coordMatrix_inr_inl,
          cellMatrix_ne _ hσ, cellMatrix_ne _ hσ.symm]
  · rw [rho_inl, rho_mid, coordMatrix_inl_mid, mul_zero]
    split_ifs <;> simp [coordMatrix_inl_mid, coordMatrix_inr_mid]
  · -- a block against a dual block
    rw [coordMatrix_inl_inr, mul_zero, rho_inl, rho_inr]
    by_cases hk : k = k'
    · subst hk
      split_ifs <;> simp [coordMatrix_inl_inr, coordMatrix_inr_inl]
    · have hσ : D.perm k ≠ D.perm k' := D.perm.injective.ne hk
      split_ifs <;>
        simp [coordMatrix_inl, coordMatrix_inr, coordMatrix_inl_inr, coordMatrix_inr_inl,
          cellMatrix_ne _ hσ, cellMatrix_ne _ hσ.symm]
  · rw [rho_mid, rho_inl, coordMatrix_mid_inl, mul_zero]
    split_ifs <;> simp [coordMatrix_mid_inl, coordMatrix_mid_inr]
  · simp [rho_mid, coeff_mid, coordMatrix_mid]
  · rw [rho_mid, rho_inr, coordMatrix_mid_inr, mul_zero]
    split_ifs <;> simp [coordMatrix_mid_inl, coordMatrix_mid_inr]
  · -- a dual block against a block
    rw [coordMatrix_inr_inl, mul_zero, rho_inr, rho_inl]
    by_cases hk : k = k'
    · subst hk
      split_ifs <;> simp [coordMatrix_inl_inr, coordMatrix_inr_inl]
    · have hσ : D.perm k ≠ D.perm k' := D.perm.injective.ne hk
      split_ifs <;>
        simp [coordMatrix_inl, coordMatrix_inr, coordMatrix_inl_inr, coordMatrix_inr_inl,
          cellMatrix_ne _ hσ, cellMatrix_ne _ hσ.symm]
  · rw [rho_inr, rho_mid, coordMatrix_inr_mid, mul_zero]
    split_ifs <;> simp [coordMatrix_inl_mid, coordMatrix_inr_mid]
  · -- a dual block against a dual block
    by_cases hk : k = k'
    · subst hk
      by_cases he : D.sign k = 0
      · simp only [rho_inr, coeff_inr, he, ↓reduceIte, coordMatrix_inr, cellMatrix_apply_eq,
          Pi.inv_apply, act_inv_apply_of_eq_zero D a he, Units.val_one, mul_one, one_mul]
      · simp only [rho_inr, coeff_inr, he, ↓reduceIte, coordMatrix_inl, coordMatrix_inr,
          cellMatrix_apply_eq, Pi.inv_apply, act_inv_apply_of_ne_zero D a he]
        push_cast
        rcases Nat.even_or_odd (i : ℕ) with hi | hi <;> simp only [hi.neg_one_pow] <;> ring
    · have hσ : D.perm k ≠ D.perm k' := D.perm.injective.ne hk
      rw [coordMatrix_inr, cellMatrix_ne _ (Ne.symm hk), mul_zero, rho_inr, rho_inr]
      split_ifs <;>
        simp [coordMatrix_inl, coordMatrix_inr, coordMatrix_inl_inr, coordMatrix_inr_inl,
          cellMatrix_ne _ hσ, cellMatrix_ne _ hσ.symm]

end Coordinates

/-! ### The monomial matrix -/

/-- The monomial matrix sending the basis vector of each output coordinate `x` to
`δ * coeff x` times the basis vector of `rho x`. -/
def mono (δ : Fˣ) : GeneralLinear (size b n) F :=
  monomial (perm D b) fun x => δ * coeff D b F ((cellEquiv c).symm x)

theorem mono_cellPos (δ : Fˣ) (u v : Coord b c) :
    (mono D b F δ : Matrix (Index b n) (Index b n) F) (cellPos c u) (cellPos c v) =
      if u = rho D b v then (δ : F) * coeff D b F v else 0 := by
  simp only [mono, monomial_apply, perm_cellPos, (cellPos_injective c).eq_iff,
    cellEquiv_symm_cellPos, Units.val_mul]

theorem leviHom_mul_mono (δ : Fˣ) (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F) :
    leviHom b c F (a, h) * mono D b F δ = mono D b F δ * leviHom b c F (D.act a, h) := by
  ext x y
  obtain ⟨u, rfl⟩ := cellPos_surjective c x
  obtain ⟨z, rfl⟩ := (rho D b).surjective u
  obtain ⟨v, rfl⟩ := cellPos_surjective c y
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (cellPos c (rho D b v)), Finset.sum_eq_single (cellPos c z)]
  · rw [leviHom_apply, leviHom_apply, mono_cellPos, mono_cellPos, ite_eq_left rfl,
      ite_eq_left rfl]
    linear_combination (δ : F) * coord_rho D b a h z v
  · intro w _ hw
    obtain ⟨w, rfl⟩ := cellPos_surjective c w
    rw [mono_cellPos,
      ite_eq_right fun h' => hw (congrArg (cellPos c) ((rho D b).injective h')).symm, zero_mul]
  · simp
  · intro w _ hw
    obtain ⟨w, rfl⟩ := cellPos_surjective c w
    rw [mono_cellPos, ite_eq_right (fun h' => hw (by rw [h'])), mul_zero]
  · simp

theorem mono_inv_conj (δ : Fˣ) (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F) :
    (mono D b F δ)⁻¹ * leviHom b c F (a, h) * ((mono D b F δ)⁻¹)⁻¹ =
      leviHom b c F (D.act a, h) := by
  rw [inv_inv, mul_assoc, leviHom_mul_mono, ← mul_assoc, inv_mul_cancel, one_mul]

theorem mono_mem_ofForm (δ : Fˣ) (hδ : (δ : F) * δ = 1) :
    mono D b F δ ∈ UnitaryGroup.ofForm (AlgHom.id F F) (gram b n F) := by
  rw [UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id, gram_eq]
  refine monomial_transpose_mul_mul _ _ _ (fun y => ?_) (fun y => ?_)
  · obtain ⟨u, rfl⟩ := cellPos_surjective c y
    rw [← cellPos_swap, perm_cellPos, perm_cellPos, rho_swap, cellPos_swap]
  · obtain ⟨u, rfl⟩ := cellPos_surjective c y
    rw [← cellPos_swap, perm_cellPos, cellEquiv_symm_cellPos, cellEquiv_symm_cellPos,
      Units.val_mul, Units.val_mul]
    linear_combination ((δ : F) * δ) * coeff_form D b F u +
      (gramSign b n F (cellPos c u) : F) * hδ

/-- An isometry of the form `gram b n F` has determinant `± 1`. -/
theorem det_mul_self_of_mem_ofForm {g : GeneralLinear (size b n) F}
    (hg : g ∈ UnitaryGroup.ofForm (AlgHom.id F F) (gram b n F)) :
    (g : Matrix (Index b n) (Index b n) F).det *
      (g : Matrix (Index b n) (Index b n) F).det = 1 := by
  rw [UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id] at hg
  have h := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have hG : (gram b n F).det ≠ 0 := by
    rw [← coe_gramUnit, ← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.ne_zero _
  refine mul_right_cancel₀ hG ?_
  linear_combination h

theorem det_mono (δ : Fˣ) :
    (mono D b F δ : Matrix (Index b n) (Index b n) F).det =
      (δ : F) ^ size b n * (mono D b F 1 : Matrix (Index b n) (Index b n) F).det := by
  rw [mono, mono, det_monomial, det_monomial]
  simp only [Units.val_mul, one_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

/-- The determinant of the unscaled monomial matrix. -/
def delta : Fˣ := Matrix.GeneralLinearGroup.det (mono D b F 1)

theorem delta_mul_self : (delta D b F : F) * delta D b F = 1 := by
  rw [delta, Matrix.GeneralLinearGroup.val_det_apply]
  exact det_mul_self_of_mem_ofForm b F (mono_mem_ofForm D b F 1 (by simp))

/-- The rescaled monomial matrix lies in `Sp_{2n}` or `SO_{2n+1}`. -/
theorem mono_delta_mem_points : mono D b F (delta D b F) ∈ points b n F := by
  refine Subgroup.mem_inf.mpr ⟨mono_mem_ofForm D b F _ (delta_mul_self D b F), ?_⟩
  split_ifs with hb
  · rw [MonoidHom.mem_ker]
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, det_mono]
    have hd := delta_mul_self D b F
    have hd' : (mono D b F 1 : Matrix (Index b n) (Index b n) F).det = delta D b F := by
      rw [delta, Matrix.GeneralLinearGroup.val_det_apply]
    subst hb
    rw [hd', ← pow_succ, show size .oddSO n + 1 = 2 * (n + 1) from rfl, pow_mul, sq, hd,
      one_pow]
    rfl
  · trivial

end SplitBCSignedLift

open SplitBCSignedLift in
/-- Every width-preserving signed permutation of the blocks of a standard Levi subgroup of
`Sp_{2n}` or `SO_{2n+1}` is realized by conjugation by an element of the group. -/
theorem splitBCSignedLift : SplitBCSignedLiftStatement.{u} := by
  intro p _ F b n c D
  let rep : points b n F.Carrier :=
    ⟨(mono D b F.Carrier (delta D b F.Carrier))⁻¹,
      inv_mem (mono_delta_mem_points D b F.Carrier)⟩
  have hconj : ∀ (a : c.Blocks F.Carrier) (h : points b (n - c.last) F.Carrier),
      rep * ((leviEquiv c (a, h) : leviM b c F.Carrier) : points b n F.Carrier) * rep⁻¹ =
        ((leviEquiv c (D.act a, h) : leviM b c F.Carrier) : points b n F.Carrier) := by
    intro a h
    apply Subtype.ext
    exact mono_inv_conj D b F.Carrier _ a h
  refine ⟨⟨rep, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩, fun a h => Subtype.ext (hconj a h)⟩
  · obtain ⟨⟨a, h⟩, hq⟩ := (leviEquiv c).surjective ⟨g, hg⟩
    have hg' : g = ((leviEquiv c (a, h) : leviM b c F.Carrier) : points b n F.Carrier) := by
      rw [hq]
    rw [hg', hconj]
    exact (leviEquiv c (D.act a, h)).2
  · obtain ⟨⟨a', h⟩, hq⟩ := (leviEquiv c).surjective ⟨rep * g * rep⁻¹, hg⟩
    obtain ⟨a, rfl⟩ := act_surjective D a'
    have h1 : rep * g * rep⁻¹ =
        rep * ((leviEquiv c (a, h) : leviM b c F.Carrier) : points b n F.Carrier) * rep⁻¹ := by
      rw [hconj, hq]
    rw [mul_left_inj, mul_right_inj] at h1
    rw [h1]
    exact (leviEquiv c (a, h)).2

end Langlands.Endoscopy.Tempered
