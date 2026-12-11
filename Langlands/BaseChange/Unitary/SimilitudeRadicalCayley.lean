import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Blocks
import Langlands.Group.GL.BlockLeviPart
import Langlands.Algebra.FilteredCayleyTransform
import Langlands.BaseChange.Unitary.SimilitudeElementaryFunctions
import Langlands.Group.GL.TwoBlockUnipotent
import Langlands.Group.HaarModulus

/-!
# Cayley coordinates on the standard radicals of unitary similitude groups

For a similitude model and a standard Levi shape, the block height filtration of the matrix
product algebra is a nilpotent filtration. The inverse Cayley transform is a homeomorphism from
the standard radical onto the skew-adjoint elements of its first step. It carries conjugation
by a diagonal similitude to conjugation of matrices. Left translations of the radical are
triangular for the grading of the skew-adjoint radical by block height.
-/

noncomputable section

set_option autoImplicit false

open Finset

namespace Langlands.GeneralLinear.BlockShape

variable {n : ℕ} (B : BlockShape n)

theorem blockOffset_zero : B.blockOffset 0 = 0 := by
  simp [blockOffset]

theorem blockOffset_succ_fin (l : Fin B.length) :
    B.blockOffset (l + 1) = B.blockOffset l + B.size l := by
  rw [blockOffset, sum_range_succ, dite_eq_left l.2]
  rfl

theorem blockOffset_mono {r r' : ℕ} (h : r ≤ r') : B.blockOffset r ≤ B.blockOffset r' :=
  sum_le_sum_of_subset (range_subset_range.mpr h)

theorem coordinateBlock_index_eq_label (i : Fin B.length) (a : Fin (B.size i)) :
    B.coordinateBlock (B.index i a) = i := by
  change (B.indexEquiv.symm (B.indexEquiv ⟨i, a⟩)).1 = i
  rw [Equiv.symm_apply_apply]

theorem exists_index_eq (x : Fin n) : ∃ a, B.index (B.coordinateBlock x) a = x := by
  obtain ⟨⟨l, a⟩, rfl⟩ := B.indexEquiv.surjective x
  rw [show B.coordinateBlock (B.indexEquiv ⟨l, a⟩) = l from B.coordinateBlock_index_eq_label l a]
  exact ⟨a, rfl⟩

theorem le_coordinateBlock_iff_blockOffset_le (r : ℕ) (x : Fin n) :
    r ≤ (B.coordinateBlock x : ℕ) ↔ B.blockOffset r ≤ x := by
  obtain ⟨⟨l, a⟩, rfl⟩ := B.indexEquiv.surjective x
  have hx : (B.indexEquiv ⟨l, a⟩ : ℕ) = B.blockOffset l + a := B.val_index_eq_blockOffset l a
  have hcb : B.coordinateBlock (B.indexEquiv ⟨l, a⟩) = l := B.coordinateBlock_index_eq_label l a
  rw [hcb, hx]
  constructor
  · intro h
    exact (B.blockOffset_mono h).trans (Nat.le_add_right _ _)
  · intro h
    by_contra hlt
    have h1 : B.blockOffset (l.val + 1) ≤ B.blockOffset r := B.blockOffset_mono (by omega)
    rw [B.blockOffset_succ_fin] at h1
    have := a.2
    omega

/-- Reversing the block order and the coordinates reverses the block labels. -/
theorem reverse_coordinateBlock_rev (x : Fin n) :
    B.reverse.coordinateBlock x.rev = (B.coordinateBlock x).rev := by
  apply Fin.ext
  rw [Fin.val_rev]
  have hcb := (B.coordinateBlock x).2
  have hcb' := (B.reverse.coordinateBlock x.rev).2
  have hxv : (x.rev : ℕ) = n - (x + 1) := Fin.val_rev x
  have hxn := x.2
  have key : ∀ r : ℕ, r ≤ (B.reverse.coordinateBlock x.rev : ℕ) ↔
      r ≤ B.length - ((B.coordinateBlock x : ℕ) + 1) := by
    intro r
    rw [B.reverse.le_coordinateBlock_iff_blockOffset_le, hxv]
    by_cases hr : r ≤ B.length
    · have h := B.blockOffset_reverse_add r hr
      have h' := B.le_coordinateBlock_iff_blockOffset_le (B.length - r) x
      have hle : B.blockOffset (B.length - r) ≤ n := by
        have h4 := B.blockOffset_mono (Nat.sub_le B.length r)
        rwa [B.blockOffset_length] at h4
      constructor
      · intro h1
        by_contra h2
        have h3 := h'.mp (by omega)
        omega
      · intro h1
        by_contra h2
        have h3 : ¬ (B.length - r ≤ (B.coordinateBlock x : ℕ)) := by omega
        rw [h'] at h3
        omega
    · have h := B.reverse.blockOffset_mono (show B.length ≤ r by omega)
      have h0 := B.blockOffset_reverse_add B.length le_rfl
      rw [Nat.sub_self, B.blockOffset_zero, add_zero] at h0
      change B.reverse.blockOffset B.length ≤ B.reverse.blockOffset r at h
      constructor <;> intro h1 <;> omega
  exact le_antisymm ((key _).mp le_rfl) ((key _).mpr le_rfl)

variable {R : Type*} [CommRing R]

/-- Strict upper block triangularity in terms of block labels of coordinates. -/
theorem isStrictUpper_iff_coordinateBlock (X : Matrix (Fin n) (Fin n) R) :
    B.IsStrictUpper X ↔
      ∀ x y, (B.coordinateBlock y : ℕ) < B.coordinateBlock x + 1 → X x y = 0 := by
  constructor
  · intro h x y hxy
    obtain ⟨a, ha⟩ := B.exists_index_eq x
    obtain ⟨b, hb⟩ := B.exists_index_eq y
    rw [← ha, ← hb]
    exact h _ _ a b (Fin.le_iff_val_le_val.mpr (by omega))
  · intro h i j a b hji
    apply h
    rw [B.coordinateBlock_index_eq_label, B.coordinateBlock_index_eq_label]
    have := Fin.le_iff_val_le_val.mp hji
    omega

end Langlands.GeneralLinear.BlockShape

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)
open Langlands.Algebra

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum n)

/-- The element `1/2` of the matrix product algebra. -/
@[instance_reducible]
def invertibleTwo : Invertible (2 : D.R) where
  invOf := algebraMap ℚ D.R (1 / 2)
  invOf_mul_self := by
    rw [← map_ofNat (algebraMap ℚ D.R) 2, ← map_mul]
    norm_num
  mul_invOf_self := by
    rw [← map_ofNat (algebraMap ℚ D.R) 2, ← map_mul]
    norm_num

end UnramifiedUnitaryDatum

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)
  (P : StandardLeviShape C.unitary)

attribute [local instance] UnramifiedUnitaryDatum.invertibleTwo

/-- The adjoint in matrix entries: `x* (w, i, j) = c (x (w̄, rev j, rev i))`. -/
theorem involution_apply_entry (A : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    C.unitary.involution A w i j = C.unitary.c w (A (C.unitary.bar w) j.rev i.rev) := by
  let J := C.unitary.form w
  have hJ (a b : Fin n) : J.val a b = if a.rev = b then 1 else 0 := C.standardForm w a b
  have hleft (X : Matrix (Fin n) (Fin n) (C.unitary.B w)) (a b : Fin n) :
      (J.val * X) a b = X a.rev b := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single a.rev]
    · rw [hJ, ite_eq_left rfl, one_mul]
    · intro k hk
      rw [hJ, ite_eq_right (Ne.symm hk), zero_mul]
  have hright (X : Matrix (Fin n) (Fin n) (C.unitary.B w)) (a b : Fin n) :
      (X * J.val) a b = X a b.rev := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single b.rev]
    · rw [hJ, Fin.rev_rev, ite_eq_left rfl, mul_one]
    · intro k hk
      have hkb : k.rev ≠ b := fun he => hk (by rw [← he, Fin.rev_rev])
      rw [hJ, ite_eq_right hkb, mul_zero]
  have hsq : J * J = 1 := by
    apply Units.ext
    ext a b
    change (J.val * J.val) a b = (1 : Matrix _ _ (C.unitary.B w)) a b
    rw [hleft, hJ, Fin.rev_rev, Matrix.one_apply]
  have hinv : (J⁻¹).val = J.val := by
    have he : J⁻¹ = J := by
      calc
        J⁻¹ = J⁻¹ * (J * J) := by rw [hsq, mul_one]
        _ = J := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    exact congrArg Units.val he
  change ((J.val * C.unitary.conjugateTranspose A w) * (J⁻¹).val) i j = _
  rw [hinv, hright, hleft, C.unitary.conjugateTranspose_apply]

/-- The block height filtration: `x ∈ F k` when every entry `x (w, i, j)` whose column block
is less than `k` steps to the right of its row block vanishes. -/
def addRadicalFiltration (k : ℕ) : AddSubgroup C.unitary.R where
  carrier := {x | ∀ w i j, ((P.blocks w).coordinateBlock j : ℕ) <
    (P.blocks w).coordinateBlock i + k → x w i j = 0}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := by
    intro x y hx hy w i j h
    change x w i j + y w i j = 0
    rw [hx w i j h, hy w i j h, add_zero]
  neg_mem' := by
    intro x hx w i j h
    change -x w i j = 0
    rw [hx w i j h, neg_zero]

theorem mem_radicalFiltration {k : ℕ} {x : C.unitary.R} :
    x ∈ C.addRadicalFiltration P k ↔ ∀ w i j, ((P.blocks w).coordinateBlock j : ℕ) <
      (P.blocks w).coordinateBlock i + k → x w i j = 0 := Iff.rfl

/-- The block height filtration is multiplicative and vanishes from index `n` on. -/
theorem isNilpotentFiltration_radicalFiltration :
    IsNilpotentFiltration (C.addRadicalFiltration P) n where
  antitone := by
    intro a b hab x hx
    exact (C.mem_radicalFiltration P).mpr fun w i j h =>
      (C.mem_radicalFiltration P).mp hx w i j (by omega)
  mul_mem := by
    intro a b x y hx hy
    refine (C.mem_radicalFiltration P).mpr fun w i j h => ?_
    change (x w * y w) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : ((P.blocks w).coordinateBlock l : ℕ) < (P.blocks w).coordinateBlock i + a
    · rw [(C.mem_radicalFiltration P).mp hx w i l hl, zero_mul]
    · rw [(C.mem_radicalFiltration P).mp hy w l j (by omega), mul_zero]
  eq_bot := by
    rw [eq_bot_iff]
    intro x hx
    rw [AddSubgroup.mem_bot]
    funext w i j
    apply (C.mem_radicalFiltration P).mp hx w i j
    have := ((P.blocks w).coordinateBlock j).2
    have := (P.blocks w).length_le
    omega

theorem invOf_two_mem_radicalFiltration : ⅟(2 : C.unitary.R) ∈ C.addRadicalFiltration P 0 := by
  refine (C.mem_radicalFiltration P).mpr fun w i j h => ?_
  have hij : i ≠ j := by
    rintro rfl
    omega
  change (algebraMap ℚ C.unitary.R (1 / 2)) w i j = 0
  rw [Pi.algebraMap_apply, Matrix.algebraMap_matrix_apply, ite_eq_right hij]

/-- The adjoint preserves the block height filtration, because the shape on the conjugate
factor is the reversed shape. -/
theorem involution_mem_radicalFiltration {k : ℕ} {x : C.unitary.R}
    (hx : x ∈ C.addRadicalFiltration P k) :
    C.unitary.involution x ∈ C.addRadicalFiltration P k := by
  refine (C.mem_radicalFiltration P).mpr fun w i j h => ?_
  have h' : ((P.blocks (C.unitary.bar w)).coordinateBlock i.rev : ℕ) <
      (P.blocks (C.unitary.bar w)).coordinateBlock j.rev + k := by
    rw [P.reverseBlocks w, BlockShape.reverse_coordinateBlock_rev,
      BlockShape.reverse_coordinateBlock_rev, Fin.val_rev, Fin.val_rev]
    have := ((P.blocks w).coordinateBlock i).2
    have := ((P.blocks w).coordinateBlock j).2
    omega
  rw [C.involution_apply_entry, (C.mem_radicalFiltration P).mp hx (C.unitary.bar w) j.rev i.rev h',
    map_zero]

/-- Membership in the standard radical is membership of `g - 1` in the first filtration step. -/
theorem mem_standardRadical_iff (g : C.G) :
    g ∈ C.standardRadical P ↔ (C.matrixUnit g : C.unitary.R) - 1 ∈ C.addRadicalFiltration P 1 := by
  rw [mem_radicalFiltration]
  simp only [standardRadical, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, true_imp_iff]
  refine forall_congr' fun w => ?_
  rw [BlockShape.mem_unipotentSubgroup_iff_isStrictUpper,
    BlockShape.isStrictUpper_iff_coordinateBlock]
  rfl

theorem involution_sub_one (x : C.unitary.R) :
    C.unitary.involution (x - 1) = C.unitary.involution x - 1 := by
  have h := map_sub C.unitary.involution.linear x 1
  rw [show C.unitary.involution.linear 1 = 1 from C.unitary.involution.apply_one] at h
  exact h

theorem involution_neg (x : C.unitary.R) :
    C.unitary.involution (-x) = -C.unitary.involution x :=
  map_neg C.unitary.involution.linear x

/-- The similitude equation `g g* = ν` in the matrix algebra. -/
theorem matrixUnit_mul_involution (g : C.G) :
    (C.matrixUnit g : C.unitary.R) * C.unitary.involution (C.matrixUnit g : C.unitary.R) =
      C.scalarMatrix (C.multiplier g : S) :=
  (C.adjoint.mem_similitudes_iff g.val).mp g.property

/-- Elements of the standard radical have multiplier one: the multiplier is a diagonal entry
of `g g*`, and `g g*` is block upper unitriangular. -/
theorem multiplier_eq_one_of_mem_standardRadical [NeZero n] {g : C.G}
    (hg : g ∈ C.standardRadical P) : C.multiplier g = 1 := by
  have hF := C.isNilpotentFiltration_radicalFiltration P
  have hu := (C.mem_standardRadical_iff P g).mp hg
  have hσu := C.involution_mem_radicalFiltration P hu
  rw [involution_sub_one] at hσu
  have hprod := hF.mul_sub_one_mem hu hσu
  rw [matrixUnit_mul_involution] at hprod
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hentry (w : C.unitary.W) : C.scalar (C.multiplier g : S) w = 1 := by
    have h := (C.mem_radicalFiltration P).mp hprod w i₀ i₀ (by omega)
    exact sub_eq_zero.mp (by simpa [Matrix.one_apply] using h)
  apply Units.ext
  apply C.scalar_closedEmbedding.injective
  rw [Units.val_one, map_one]
  funext w
  exact hentry w

/-- Elements of the standard radical are unitary: `g g* = 1`. -/
theorem matrixUnit_mul_involution_of_mem_standardRadical [NeZero n] {g : C.G}
    (hg : g ∈ C.standardRadical P) :
    (C.matrixUnit g : C.unitary.R) * C.unitary.involution (C.matrixUnit g : C.unitary.R) = 1 := by
  rw [matrixUnit_mul_involution, C.multiplier_eq_one_of_mem_standardRadical P hg, Units.val_one,
    map_one]

/-- The skew-adjoint elements of the first step of the block height filtration: the Lie algebra
of the standard radical. -/
def antiRadical : AddSubgroup C.unitary.R where
  carrier := {x | x ∈ C.addRadicalFiltration P 1 ∧ C.unitary.involution x = -x}
  zero_mem' := ⟨zero_mem _, by rw [C.unitary.involution.apply_zero, neg_zero]⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨add_mem hx hy, by rw [C.unitary.involution.apply_add, hx', hy', neg_add]⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨neg_mem hx, by rw [involution_neg, hx']⟩

theorem mem_antiRadical {x : C.unitary.R} :
    x ∈ C.antiRadical P ↔ x ∈ C.addRadicalFiltration P 1 ∧ C.unitary.involution x = -x := Iff.rfl

/-- The involution as an additive map, for the Cayley lemmas. -/
abbrev involutionAddHom : C.unitary.R →+ C.unitary.R := C.unitary.involution.linear.toAddMonoidHom

theorem cayleyInv_mem_antiRadical [NeZero n] {g : C.G} (hg : g ∈ C.standardRadical P) :
    nilCayleyInv n (C.matrixUnit g : C.unitary.R) ∈ C.antiRadical P := by
  have hF := C.isNilpotentFiltration_radicalFiltration P
  have h2 := C.invOf_two_mem_radicalFiltration P
  have hu := (C.mem_standardRadical_iff P g).mp hg
  refine ⟨hF.cayleyInv_mem h2 hu, ?_⟩
  exact (hF.mul_antiMap_eq_one_iff h2 (C.involutionAddHom) C.unitary.involution.apply_one
    C.unitary.involution.apply_mul (fun x hx => C.involution_mem_radicalFiltration P hx) hu).mp
    (C.matrixUnit_mul_involution_of_mem_standardRadical P hg)

/-- The Cayley transform of an element of the skew-adjoint radical, as a unit. -/
def antiRadicalCayleyUnit {x : C.unitary.R} (hx : x ∈ C.antiRadical P) : C.unitary.H where
  val := nilCayley n x
  inv := nilCayley n (-x)
  val_inv := by
    have h := (C.isNilpotentFiltration_radicalFiltration P).cayley_neg_mul_cayley (neg_mem hx.1)
    rwa [neg_neg] at h
  inv_val := (C.isNilpotentFiltration_radicalFiltration P).cayley_neg_mul_cayley hx.1

theorem cayleyUnit_mem_similitudes {x : C.unitary.R} (hx : x ∈ C.antiRadical P) :
    (C.antiRadicalCayleyUnit P hx, (1 : Sˣ)) ∈ C.adjoint.similitudes := by
  have hF := C.isNilpotentFiltration_radicalFiltration P
  have h2 := C.invOf_two_mem_radicalFiltration P
  rw [C.adjoint.mem_similitudes_iff]
  change nilCayley n x * C.unitary.involution (nilCayley n x) = C.scalarMatrix ((1 : Sˣ) : S)
  rw [Units.val_one, map_one]
  refine (hF.mul_antiMap_eq_one_iff h2 (C.involutionAddHom) C.unitary.involution.apply_one
    C.unitary.involution.apply_mul (fun x hx => C.involution_mem_radicalFiltration P hx)
    (hF.cayley_sub_one_mem hx.1)).mpr ?_
  change C.unitary.involution (nilCayleyInv n (nilCayley n x)) = -nilCayleyInv n (nilCayley n x)
  rw [hF.cayleyInv_cayley hx.1]
  exact hx.2

/-- The Cayley transform of an element of the skew-adjoint radical, as a similitude. -/
def cayleyElement {x : C.unitary.R} (hx : x ∈ C.antiRadical P) : C.G :=
  ⟨(C.antiRadicalCayleyUnit P hx, 1), C.cayleyUnit_mem_similitudes P hx⟩

theorem matrixUnit_cayleyElement {x : C.unitary.R} (hx : x ∈ C.antiRadical P) :
    (C.matrixUnit (C.cayleyElement P hx) : C.unitary.R) = nilCayley n x := rfl

theorem cayleyElement_mem_standardRadical {x : C.unitary.R} (hx : x ∈ C.antiRadical P) :
    C.cayleyElement P hx ∈ C.standardRadical P := by
  rw [mem_standardRadical_iff, matrixUnit_cayleyElement]
  exact (C.isNilpotentFiltration_radicalFiltration P).cayley_sub_one_mem hx.1

/-- The inverse Cayley transform identifies the standard radical with the skew-adjoint part of
the first filtration step. -/
def radicalCayleyEquiv [NeZero n] : C.standardRadical P ≃ C.antiRadical P where
  toFun g := ⟨nilCayleyInv n (C.matrixUnit g.val : C.unitary.R),
    C.cayleyInv_mem_antiRadical P g.2⟩
  invFun x := ⟨C.cayleyElement P x.2, C.cayleyElement_mem_standardRadical P x.2⟩
  left_inv g := by
    have hF := C.isNilpotentFiltration_radicalFiltration P
    have h2 := C.invOf_two_mem_radicalFiltration P
    have hu := (C.mem_standardRadical_iff P g.val).mp g.2
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      exact hF.cayley_cayleyInv h2 hu
    · exact (C.multiplier_eq_one_of_mem_standardRadical P g.2).symm
  right_inv x := Subtype.ext ((C.isNilpotentFiltration_radicalFiltration P).cayleyInv_cayley x.2.1)

theorem radicalCayleyEquiv_apply [NeZero n] (g : C.standardRadical P) :
    (C.radicalCayleyEquiv P g : C.unitary.R) = nilCayleyInv n (C.matrixUnit g.val : C.unitary.R) :=
  rfl

theorem matrixUnit_radicalCayleyEquiv_symm_apply [NeZero n] (x : C.antiRadical P) :
    (C.matrixUnit ((C.radicalCayleyEquiv P).symm x).val : C.unitary.R) = nilCayley n (x : C.unitary.R) :=
  rfl

theorem continuous_nilCayley : Continuous (nilCayley (R := C.unitary.R) n) := by
  unfold nilCayley truncGeomSum
  fun_prop

theorem continuous_nilCayleyInv : Continuous (nilCayleyInv (R := C.unitary.R) n) := by
  unfold nilCayleyInv truncGeomSum
  fun_prop

/-- The inverse Cayley transform as a homeomorphism. -/
def radicalCayleyHomeomorph [NeZero n] : C.standardRadical P ≃ₜ C.antiRadical P where
  toEquiv := C.radicalCayleyEquiv P
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact C.continuous_nilCayleyInv.comp
      (Units.continuous_val.comp (C.continuous_matrixUnit.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ continuous_const
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact C.continuous_nilCayley.comp continuous_subtype_val
    · exact C.continuous_nilCayley.comp continuous_subtype_val.neg

/-- Keep the entries whose column block lies exactly `k` steps right of the row block. -/
def heightMask (k : ℕ) : C.unitary.R →+ C.unitary.R where
  toFun x w i j := if ((P.blocks w).coordinateBlock j : ℕ) = (P.blocks w).coordinateBlock i + k
    then x w i j else 0
  map_zero' := by
    funext w i j
    change (if _ then (0 : C.unitary.B w) else 0) = 0
    exact ite_self 0
  map_add' x y := by
    funext w i j
    change (if _ then x w i j + y w i j else 0) =
      (if _ then x w i j else 0) + (if _ then y w i j else 0)
    split_ifs <;> simp

theorem heightMask_apply (k : ℕ) (x : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    C.heightMask P k x w i j = if ((P.blocks w).coordinateBlock j : ℕ) =
      (P.blocks w).coordinateBlock i + k then x w i j else 0 := rfl

theorem continuous_heightMask (k : ℕ) : Continuous (C.heightMask P k) := by
  refine continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun x : C.unitary.R => if ((P.blocks w).coordinateBlock j : ℕ) =
    (P.blocks w).coordinateBlock i + k then x w i j else 0
  split_ifs
  · exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply w))
  · exact continuous_const

theorem heightMask_mem (k : ℕ) (x : C.unitary.R) : C.heightMask P k x ∈ C.addRadicalFiltration P k := by
  refine (C.mem_radicalFiltration P).mpr fun w i j h => ?_
  rw [heightMask_apply, ite_eq_right (by omega)]

theorem heightMask_heightMask (k l : ℕ) (x : C.unitary.R) :
    C.heightMask P k (C.heightMask P l x) = if k = l then C.heightMask P l x else 0 := by
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl]
    funext w i j
    rw [heightMask_apply, heightMask_apply]
    split_ifs <;> rfl
  · rw [ite_eq_right hkl]
    funext w i j
    rw [heightMask_apply, heightMask_apply]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl

theorem heightMask_eq_zero_of_mem {k : ℕ} {x : C.unitary.R} (hx : x ∈ C.addRadicalFiltration P (k + 1)) :
    C.heightMask P k x = 0 := by
  funext w i j
  rw [heightMask_apply]
  split_ifs with h
  · exact (C.mem_radicalFiltration P).mp hx w i j (by omega)
  · rfl

theorem mem_of_heightMask_eq_zero {k : ℕ} {x : C.unitary.R} (hx : x ∈ C.addRadicalFiltration P 1)
    (h : ∀ l, 1 ≤ l → l ≤ k → C.heightMask P l x = 0) : x ∈ C.addRadicalFiltration P (k + 1) := by
  refine (C.mem_radicalFiltration P).mpr fun w i j hij => ?_
  by_cases h1 : ((P.blocks w).coordinateBlock j : ℕ) < (P.blocks w).coordinateBlock i + 1
  · exact (C.mem_radicalFiltration P).mp hx w i j h1
  · set l := ((P.blocks w).coordinateBlock j : ℕ) - (P.blocks w).coordinateBlock i
    have he := congrFun (congrFun (congrFun (h l (by omega) (by omega)) w) i) j
    rw [heightMask_apply, ite_eq_left (by omega)] at he
    exact he

theorem sum_heightMask {x : C.unitary.R} (hx : x ∈ C.addRadicalFiltration P 1) :
    ∑ k : Fin n, C.heightMask P (k + 1) x = x := by
  funext w i j
  let ev : C.unitary.R →+ C.unitary.B w :=
    { toFun := fun y => y w i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ k : Fin n, C.heightMask P (k + 1) x) = x w i j
  rw [map_sum]
  change ∑ k : Fin n, C.heightMask P (k + 1) x w i j = x w i j
  simp only [heightMask_apply]
  by_cases h1 : ((P.blocks w).coordinateBlock j : ℕ) < (P.blocks w).coordinateBlock i + 1
  · have hz := (C.mem_radicalFiltration P).mp hx w i j h1
    rw [hz]
    exact Finset.sum_eq_zero fun k _ => ite_self 0
  · have hlt := ((P.blocks w).coordinateBlock j).2
    have hle := (P.blocks w).length_le
    let k₀ : Fin n := ⟨((P.blocks w).coordinateBlock j : ℕ) - (P.blocks w).coordinateBlock i - 1,
      by omega⟩
    rw [Finset.sum_eq_single k₀]
    · rw [ite_eq_left (by simp only [k₀]; omega)]
    · intro k _ hk
      rw [ite_eq_right]
      intro he
      apply hk
      ext
      simp only [k₀]
      omega
    · intro h
      exact absurd (Finset.mem_univ k₀) h

/-- The adjoint commutes with the height masks, because it reverses both blocks. -/
theorem involution_heightMask (k : ℕ) (x : C.unitary.R) :
    C.unitary.involution (C.heightMask P k x) = C.heightMask P k (C.unitary.involution x) := by
  funext w i j
  rw [C.involution_apply_entry, heightMask_apply, heightMask_apply, C.involution_apply_entry,
    P.reverseBlocks w, BlockShape.reverse_coordinateBlock_rev,
    BlockShape.reverse_coordinateBlock_rev, Fin.val_rev, Fin.val_rev]
  have := ((P.blocks w).coordinateBlock i).2
  have := ((P.blocks w).coordinateBlock j).2
  by_cases h : ((P.blocks w).coordinateBlock j : ℕ) = (P.blocks w).coordinateBlock i + k
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]

theorem heightMask_mem_antiRadical {k : ℕ} (hk : 1 ≤ k) {x : C.unitary.R}
    (hx : x ∈ C.antiRadical P) : C.heightMask P k x ∈ C.antiRadical P :=
  ⟨(C.isNilpotentFiltration_radicalFiltration P).mem_of_le hk (C.heightMask_mem P k x),
    by rw [involution_heightMask, hx.2, map_neg]⟩

/-- The skew-adjoint elements of block height exactly `k`. -/
def heightPiece (k : ℕ) : AddSubgroup C.unitary.R where
  carrier := {x | x ∈ C.antiRadical P ∧ C.heightMask P k x = x}
  zero_mem' := ⟨zero_mem _, map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨add_mem hx hy, by rw [map_add, hx', hy']⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨neg_mem hx, by rw [map_neg, hx']⟩

/-- The skew-adjoint radical is the direct sum of its pieces of heights `1, …, n`. -/
def heightGrading : C.antiRadical P ≃ₜ+ ∀ k : Fin n, C.heightPiece P (k + 1) where
  toFun x k := ⟨C.heightMask P (k + 1) x,
    C.heightMask_mem_antiRadical P (Nat.le_add_left 1 k) x.2,
    by rw [heightMask_heightMask, ite_eq_left rfl]⟩
  invFun f := ⟨∑ k, (f k : C.unitary.R), sum_mem fun k _ => (f k).2.1⟩
  left_inv x := Subtype.ext (C.sum_heightMask P x.2.1)
  right_inv f := by
    funext k
    apply Subtype.ext
    change C.heightMask P (k + 1) (∑ l, (f l : C.unitary.R)) = f k
    rw [map_sum]
    have hl (l : Fin n) : C.heightMask P (k + 1) (f l : C.unitary.R) =
        if l = k then (f k : C.unitary.R) else 0 := by
      rw [← (f l).2.2, heightMask_heightMask, (f l).2.2]
      by_cases h : l = k
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (fun he => h (Fin.ext (by omega))), ite_eq_right h]
    simp_rw [hl]
    rw [Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k)]
  map_add' x y := by
    funext k
    apply Subtype.ext
    exact map_add _ _ _
  continuous_toFun := continuous_pi fun k =>
    (((C.continuous_heightMask P _).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun :=
    (continuous_finsetSum _ fun k _ => continuous_subtype_val.comp (continuous_apply k)).subtype_mk _

theorem heightGrading_apply (x : C.antiRadical P) (k : Fin n) :
    (C.heightGrading P x k : C.unitary.R) = C.heightMask P (k + 1) x := rfl

theorem radicalCayley_mul_apply [NeZero n] (g : C.standardRadical P) (v : C.antiRadical P) :
    (C.radicalCayleyHomeomorph P (g * (C.radicalCayleyHomeomorph P).symm v) : C.unitary.R) =
      nilCayleyInv n ((C.matrixUnit g.val : C.unitary.R) * nilCayley n (v : C.unitary.R)) := by
  change nilCayleyInv n (C.matrixUnit (g.val * _) : C.unitary.R) = _
  rw [map_mul, Units.val_mul]
  rfl

/-- **Triangularity of left translations in Cayley coordinates.** The change of the height
`k + 1` component under a left translation of the radical depends only on the components of
smaller height. -/
theorem heightGrading_triangular [NeZero n] (g : C.standardRadical P) (i : Fin n)
    (v v' : C.antiRadical P)
    (h : ∀ j : Fin n, (j : ℕ) < i → C.heightGrading P v j = C.heightGrading P v' j) :
    C.heightGrading P (C.radicalCayleyHomeomorph P (g * (C.radicalCayleyHomeomorph P).symm v)) i -
        C.heightGrading P v i =
      C.heightGrading P
          (C.radicalCayleyHomeomorph P (g * (C.radicalCayleyHomeomorph P).symm v')) i -
        C.heightGrading P v' i := by
  have hF := C.isNilpotentFiltration_radicalFiltration P
  have h2 := C.invOf_two_mem_radicalFiltration P
  have hh := (C.mem_standardRadical_iff P g.val).mp g.2
  have hu := hF.cayley_sub_one_mem (m := n) v.2.1
  have hu' := hF.cayley_sub_one_mem (m := n) v'.2.1
  have hvv : (v : C.unitary.R) - v' ∈ C.addRadicalFiltration P (i + 1) := by
    refine C.mem_of_heightMask_eq_zero P (sub_mem v.2.1 v'.2.1) fun l hl1 hli => ?_
    have hj := congrArg Subtype.val (h ⟨l - 1, by omega⟩ (by show l - 1 < (i : ℕ); omega))
    rw [heightGrading_apply, heightGrading_apply] at hj
    have hl : l - 1 + 1 = l := Nat.sub_add_cancel hl1
    simp only [hl] at hj
    rw [map_sub, hj, sub_self]
  have hD := hF.cayleyInv_mul_sub_mem h2 hh hu hu'
    (by rwa [hF.cayleyInv_cayley v.2.1, hF.cayleyInv_cayley v'.2.1])
  rw [hF.cayleyInv_cayley v.2.1, hF.cayleyInv_cayley v'.2.1] at hD
  have hz := C.heightMask_eq_zero_of_mem P hD
  apply Subtype.ext
  simp only [AddSubgroup.coe_sub, heightGrading_apply, radicalCayley_mul_apply]
  rw [← map_sub, ← map_sub, ← sub_eq_zero, ← map_sub]
  exact hz

/-- Conjugation by a unit, as a ring endomorphism. -/
def unitConj (a : C.unitary.H) : C.unitary.R →+* C.unitary.R where
  toFun x := a * x * (a⁻¹ : C.unitary.H)
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]

theorem unitConj_apply (a : C.unitary.H) (x : C.unitary.R) :
    C.unitConj a x = a * x * (a⁻¹ : C.unitary.H) := rfl

theorem unitConj_inv_unitConj (a : C.unitary.H) (x : C.unitary.R) :
    C.unitConj a⁻¹ (C.unitConj a x) = x := by
  simp [unitConj_apply, mul_assoc]

theorem unitConj_unitConj_inv (a : C.unitary.H) (x : C.unitary.R) :
    C.unitConj a (C.unitConj a⁻¹ x) = x := by
  simp [unitConj_apply, mul_assoc]

/-- Conjugation by a similitude commutes with the adjoint. -/
theorem involution_unitConj (g : C.G) (x : C.unitary.R) :
    C.unitary.involution (C.unitConj (C.matrixUnit g) x) =
      C.unitConj (C.matrixUnit g) (C.unitary.involution x) := by
  set a : C.unitary.R := (C.matrixUnit g : C.unitary.R)
  set b : C.unitary.R := (((C.matrixUnit g)⁻¹ : C.unitary.H) : C.unitary.R)
  set s : S := (C.multiplier g : S)
  set s' : S := (C.multiplier g⁻¹ : S)
  have hc (r : S) (y : C.unitary.R) : C.scalarMatrix r * y = y * C.scalarMatrix r :=
    Algebra.commutes r y
  have ha : a * C.unitary.involution a = C.scalarMatrix s := C.matrixUnit_mul_involution g
  have hb : b * C.unitary.involution b = C.scalarMatrix s' := by
    have h := C.matrixUnit_mul_involution g⁻¹
    rwa [map_inv] at h
  have hσa : C.unitary.involution a = b * C.scalarMatrix s := by
    rw [← ha, ← mul_assoc]
    simp [a, b]
  have hσb : C.unitary.involution b = a * C.scalarMatrix s' := by
    rw [← hb, ← mul_assoc]
    simp [a, b]
  have hss : C.scalarMatrix s' * C.scalarMatrix s = 1 := by
    rw [← map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one]
  change C.unitary.involution (a * x * b) = a * C.unitary.involution x * b
  calc C.unitary.involution (a * x * b)
      = C.unitary.involution b * C.unitary.involution x * C.unitary.involution a := by
        rw [C.unitary.involution.apply_mul, C.unitary.involution.apply_mul, mul_assoc]
    _ = a * (C.scalarMatrix s' * (C.unitary.involution x * b)) * C.scalarMatrix s := by
        rw [hσa, hσb]
        simp only [mul_assoc]
    _ = a * ((C.unitary.involution x * b) * C.scalarMatrix s') * C.scalarMatrix s := by
        rw [hc]
    _ = a * C.unitary.involution x * b * (C.scalarMatrix s' * C.scalarMatrix s) := by
        simp only [mul_assoc]
    _ = a * C.unitary.involution x * b := by rw [hss, mul_one]

/-- A diagonal similitude has diagonal matrix components. -/
theorem matrixUnit_apply_of_mem_T {t : C.G} (ht : t ∈ C.T) (w : C.unitary.W) {i j : Fin n}
    (hij : i ≠ j) : (C.matrixUnit t : C.unitary.R) w i j = 0 :=
  congrFun ((C.mem_T_iff t).mp ht hij) w

/-- Entries of `a x b` for `a, b` diagonal in every factor. -/
theorem mul_mul_apply_of_diag {a b : C.unitary.R} (ha : ∀ w i j, i ≠ j → a w i j = 0)
    (hb : ∀ w i j, i ≠ j → b w i j = 0) (x : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    (a * x * b) w i j = a w i i * x w i j * b w j j := by
  change ((a w * x w) * b w) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rw [ha w i k (Ne.symm hk), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    rw [hb w k j hk, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Entries of the conjugate of `x` by a diagonal similitude. -/
theorem unitConj_apply_of_mem_T {t : C.G} (ht : t ∈ C.T) (x : C.unitary.R) (w : C.unitary.W)
    (i j : Fin n) :
    C.unitConj (C.matrixUnit t) x w i j = (C.matrixUnit t : C.unitary.R) w i i * x w i j *
      (C.matrixUnit t⁻¹ : C.unitary.R) w j j := by
  rw [unitConj_apply, ← map_inv]
  exact C.mul_mul_apply_of_diag (fun w i j h => C.matrixUnit_apply_of_mem_T ht w h)
    (fun w i j h => C.matrixUnit_apply_of_mem_T (inv_mem ht) w h) x w i j

theorem unitConj_mem_radicalFiltration_of_mem_T {t : C.G} (ht : t ∈ C.T) {k : ℕ}
    {x : C.unitary.R} (hx : x ∈ C.addRadicalFiltration P k) :
    C.unitConj (C.matrixUnit t) x ∈ C.addRadicalFiltration P k := by
  refine (C.mem_radicalFiltration P).mpr fun w i j h => ?_
  rw [C.unitConj_apply_of_mem_T ht, (C.mem_radicalFiltration P).mp hx w i j h, mul_zero, zero_mul]

theorem unitConj_mem_antiRadical_of_mem_T {t : C.G} (ht : t ∈ C.T) {x : C.unitary.R}
    (hx : x ∈ C.antiRadical P) : C.unitConj (C.matrixUnit t) x ∈ C.antiRadical P :=
  ⟨C.unitConj_mem_radicalFiltration_of_mem_T P ht hx.1,
    by rw [involution_unitConj, hx.2, map_neg]⟩

theorem continuous_unitConj (a : C.unitary.H) : Continuous (C.unitConj a) :=
  (continuous_const.mul continuous_id).mul continuous_const

/-- Conjugation by a diagonal similitude on the skew-adjoint radical. -/
def antiRadicalConj {t : C.G} (ht : t ∈ C.T) : C.antiRadical P ≃ₜ+ C.antiRadical P where
  toFun x := ⟨C.unitConj (C.matrixUnit t) x, C.unitConj_mem_antiRadical_of_mem_T P ht x.2⟩
  invFun x := ⟨C.unitConj (C.matrixUnit t⁻¹) x,
    C.unitConj_mem_antiRadical_of_mem_T P (inv_mem ht) x.2⟩
  left_inv x := Subtype.ext (by
    change C.unitConj (C.matrixUnit t⁻¹) (C.unitConj (C.matrixUnit t) x) = x
    rw [map_inv, unitConj_inv_unitConj])
  right_inv x := Subtype.ext (by
    change C.unitConj (C.matrixUnit t) (C.unitConj (C.matrixUnit t⁻¹) x) = x
    rw [map_inv, unitConj_unitConj_inv])
  map_add' x y := Subtype.ext (map_add _ _ _)
  continuous_toFun := ((C.continuous_unitConj _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((C.continuous_unitConj _).comp continuous_subtype_val).subtype_mk _

theorem antiRadicalConj_apply {t : C.G} (ht : t ∈ C.T) (x : C.antiRadical P) :
    (C.antiRadicalConj P ht x : C.unitary.R) = C.unitConj (C.matrixUnit t) x := rfl

/-- The inverse Cayley transform intertwines conjugation on the radical with conjugation on the
skew-adjoint radical. -/
theorem radicalCayley_normalizerConj [NeZero n] [IsTopologicalRing S] {t : C.G} (ht : t ∈ C.T)
    (hN : t ∈ Subgroup.normalizer (C.standardRadical P : Set C.G)) (g : C.standardRadical P) :
    C.radicalCayleyHomeomorph P (HaarModulus.normalizerConj (C.standardRadical P) ⟨t, hN⟩ g) =
      C.antiRadicalConj P ht (C.radicalCayleyHomeomorph P g) := by
  apply Subtype.ext
  change nilCayleyInv n (C.matrixUnit (t * g.val * t⁻¹) : C.unitary.R) =
    C.unitConj (C.matrixUnit t) (nilCayleyInv n (C.matrixUnit g.val : C.unitary.R))
  rw [map_nilCayleyInv, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
  rfl

end SimilitudeModel

end Langlands.BaseChange.Unitary
