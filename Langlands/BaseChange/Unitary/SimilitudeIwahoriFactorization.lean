import Langlands.BaseChange.Unitary.SimilitudeIwahori
import Langlands.BaseChange.Unitary.SimilitudeRadicalCayley
import Langlands.Group.GL.ParahoricBlockElimination

/-!
# Iwahori factorization of the standard Iwahori subgroup of a similitude model

For a standard Levi shape `P`, every element of the standard Iwahori subgroup is a product
`l * m * u` of elements of the standard Iwahori subgroup lying in the opposite radical, the
standard Levi and the radical. The factors come from block elimination in each coefficient
factor; they are similitudes because the adjoint preserves the block upper and the block
lower triangular matrices, so that the similitude equation `g g* = ν` forces the two
unitriangular factors to be unitary.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.IsNilpotentFiltration

variable {A : Type*} [Ring A] {F : ℕ → AddSubgroup A} {m : ℕ}

/-- In a nilpotent filtration, the inverse of a unit in `1 + F 1` lies in `1 + F 1`. -/
theorem units_inv_sub_one_mem (hF : IsNilpotentFiltration F m) {h : Aˣ}
    (hh : (h : A) - 1 ∈ F 1) : ((h⁻¹ : Aˣ) : A) - 1 ∈ F 1 := by
  have hy : 1 - (h : A) ∈ F 1 := IsNilpotentFiltration.one_sub_mem hh
  have hmul : (1 - (1 - (h : A))) * ((h⁻¹ : Aˣ) : A) = 1 := by
    rw [sub_sub_cancel, Units.mul_inv]
  rw [← hF.geomSum_eq_of_mul hy hmul]
  exact hF.geomSum_sub_one_mem hy

end Langlands.Algebra.IsNilpotentFiltration

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear (BlockShape)
open Langlands.Algebra

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)
  (P : StandardLeviShape C.unitary)

/-- The opposite block height filtration: `x ∈ F⁻ k` when every entry `x (w, i, j)` whose row
block is less than `k` steps below its column block vanishes. -/
def oppositeRadicalFiltration (k : ℕ) : AddSubgroup C.unitary.R where
  carrier := {x | ∀ w i j, ((P.blocks w).coordinateBlock i : ℕ) <
    (P.blocks w).coordinateBlock j + k → x w i j = 0}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := by
    intro x y hx hy w i j h
    change x w i j + y w i j = 0
    rw [hx w i j h, hy w i j h, add_zero]
  neg_mem' := by
    intro x hx w i j h
    change -x w i j = 0
    rw [hx w i j h, neg_zero]

theorem mem_oppositeRadicalFiltration {k : ℕ} {x : C.unitary.R} :
    x ∈ C.oppositeRadicalFiltration P k ↔ ∀ w i j, ((P.blocks w).coordinateBlock i : ℕ) <
      (P.blocks w).coordinateBlock j + k → x w i j = 0 := Iff.rfl

/-- The opposite block height filtration is multiplicative and vanishes from index `n` on. -/
theorem isNilpotentFiltration_oppositeRadicalFiltration :
    IsNilpotentFiltration (C.oppositeRadicalFiltration P) n where
  antitone := by
    intro a b hab x hx
    exact (C.mem_oppositeRadicalFiltration P).mpr fun w i j h =>
      (C.mem_oppositeRadicalFiltration P).mp hx w i j (by omega)
  mul_mem := by
    intro a b x y hx hy
    refine (C.mem_oppositeRadicalFiltration P).mpr fun w i j h => ?_
    change (x w * y w) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock l + a
    · rw [(C.mem_oppositeRadicalFiltration P).mp hx w i l hl, zero_mul]
    · rw [(C.mem_oppositeRadicalFiltration P).mp hy w l j (by omega), mul_zero]
  eq_bot := by
    rw [eq_bot_iff]
    intro x hx
    rw [AddSubgroup.mem_bot]
    funext w i j
    apply (C.mem_oppositeRadicalFiltration P).mp hx w i j
    have := ((P.blocks w).coordinateBlock i).2
    have := (P.blocks w).length_le
    omega

/-- The adjoint preserves the opposite block height filtration. -/
theorem involution_mem_oppositeRadicalFiltration {k : ℕ} {x : C.unitary.R}
    (hx : x ∈ C.oppositeRadicalFiltration P k) :
    C.unitary.involution x ∈ C.oppositeRadicalFiltration P k := by
  refine (C.mem_oppositeRadicalFiltration P).mpr fun w i j h => ?_
  have h' : ((P.blocks (C.unitary.bar w)).coordinateBlock j.rev : ℕ) <
      (P.blocks (C.unitary.bar w)).coordinateBlock i.rev + k := by
    rw [P.reverseBlocks w, BlockShape.reverse_coordinateBlock_rev,
      BlockShape.reverse_coordinateBlock_rev, Fin.val_rev, Fin.val_rev]
    have := ((P.blocks w).coordinateBlock i).2
    have := ((P.blocks w).coordinateBlock j).2
    omega
  rw [C.involution_apply_entry,
    (C.mem_oppositeRadicalFiltration P).mp hx (C.unitary.bar w) j.rev i.rev h', map_zero]

/-- A block upper triangular matrix that is strictly block lower triangular vanishes. -/
theorem eq_zero_of_mem_radicalFiltration_zero {x : C.unitary.R}
    (hx : x ∈ C.addRadicalFiltration P 0) (hx' : x ∈ C.oppositeRadicalFiltration P 1) : x = 0 := by
  funext w i j
  by_cases h : ((P.blocks w).coordinateBlock j : ℕ) < (P.blocks w).coordinateBlock i + 0
  · exact (C.mem_radicalFiltration P).mp hx w i j h
  · exact (C.mem_oppositeRadicalFiltration P).mp hx' w i j (by omega)

/-- A block lower triangular matrix that is strictly block upper triangular vanishes. -/
theorem eq_zero_of_mem_oppositeRadicalFiltration_zero {x : C.unitary.R}
    (hx : x ∈ C.addRadicalFiltration P 1) (hx' : x ∈ C.oppositeRadicalFiltration P 0) : x = 0 := by
  funext w i j
  by_cases h : ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j + 0
  · exact (C.mem_oppositeRadicalFiltration P).mp hx' w i j h
  · exact (C.mem_radicalFiltration P).mp hx w i j (by omega)

/-- Scalar matrices are block upper triangular. -/
theorem scalarMatrix_mem_radicalFiltration (s : S) :
    C.scalarMatrix s ∈ C.addRadicalFiltration P 0 := by
  refine (C.mem_radicalFiltration P).mpr fun w i j h => ?_
  have hij : i ≠ j := by
    rintro rfl
    omega
  rw [C.scalarMatrix_apply, ite_eq_right hij]

/-- Scalar matrices are block lower triangular. -/
theorem scalarMatrix_mem_oppositeRadicalFiltration (s : S) :
    C.scalarMatrix s ∈ C.oppositeRadicalFiltration P 0 := by
  refine (C.mem_oppositeRadicalFiltration P).mpr fun w i j h => ?_
  have hij : i ≠ j := by
    rintro rfl
    omega
  rw [C.scalarMatrix_apply, ite_eq_right hij]

theorem one_mem_radicalFiltration : (1 : C.unitary.R) ∈ C.addRadicalFiltration P 0 := by
  have h := C.scalarMatrix_mem_radicalFiltration P 1
  rwa [map_one] at h

theorem one_mem_oppositeRadicalFiltration :
    (1 : C.unitary.R) ∈ C.oppositeRadicalFiltration P 0 := by
  have h := C.scalarMatrix_mem_oppositeRadicalFiltration P 1
  rwa [map_one] at h

/-- Membership in the opposite radical is membership of `g - 1` in the first step of the
opposite filtration. -/
theorem mem_standardOppositeRadical_iff (g : C.G) :
    g ∈ C.standardOppositeRadical P ↔
      (C.matrixUnit g : C.unitary.R) - 1 ∈ C.oppositeRadicalFiltration P 1 := by
  rw [mem_oppositeRadicalFiltration]
  simp only [standardOppositeRadical, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ,
    true_imp_iff]
  refine forall_congr' fun w => ?_
  let B := P.blocks w
  have hidx : ∀ (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j)), i ≠ j →
      B.index i a ≠ B.index j b := by
    intro i j a b hij he
    apply hij
    rw [← B.coordinateBlock_index_eq_label i a, he, B.coordinateBlock_index_eq_label]
  rw [BlockShape.mem_oppositeUnipotentSubgroup_iff, BlockShape.mem_oppositeParabolic_iff]
  change ((∀ (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j)), i < j →
      (C.matrixUnit g : C.unitary.R) w (B.index i a) (B.index j b) = 0) ∧
      ∀ (i : Fin B.length) (a b : Fin (B.size i)),
        (C.matrixUnit g : C.unitary.R) w (B.index i a) (B.index i b) = if a = b then 1 else 0) ↔
    ∀ x y, (B.coordinateBlock x : ℕ) < B.coordinateBlock y + 1 →
      (C.matrixUnit g : C.unitary.R) w x y - (1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) x y = 0
  constructor
  · rintro ⟨h1, h2⟩ x y hxy
    obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
    change (B.coordinateBlock (B.index i a) : ℕ) < B.coordinateBlock (B.index j b) + 1 at hxy
    rw [B.coordinateBlock_index_eq_label, B.coordinateBlock_index_eq_label] at hxy
    change (C.matrixUnit g : C.unitary.R) w (B.index i a) (B.index j b) -
      (1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) (B.index i a) (B.index j b) = 0
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hxy) with h | h
    · have hij : i < j := h
      rw [h1 i j a b hij, Matrix.one_apply_ne (hidx i j a b hij.ne), sub_zero]
    · have hij : i = j := Fin.ext h
      subst hij
      rw [h2 i a b]
      by_cases hab : a = b
      · subst hab
        simp
      · rw [ite_eq_right hab, Matrix.one_apply_ne ((B.index i).injective.ne hab), sub_zero]
  · intro h
    refine ⟨fun i j a b hij => ?_, fun i a b => ?_⟩
    · have hx := h (B.index i a) (B.index j b) (by
        rw [B.coordinateBlock_index_eq_label, B.coordinateBlock_index_eq_label]
        have : (i : ℕ) < j := hij
        omega)
      rwa [Matrix.one_apply_ne (hidx i j a b hij.ne), sub_zero] at hx
    · have hx := h (B.index i a) (B.index i b) (by
        rw [B.coordinateBlock_index_eq_label, B.coordinateBlock_index_eq_label]
        omega)
      rw [sub_eq_zero] at hx
      rw [hx]
      by_cases hab : a = b
      · subst hab
        simp
      · rw [ite_eq_right hab, Matrix.one_apply_ne ((B.index i).injective.ne hab)]

/-- A similitude whose coefficient matrices vanish off the diagonal blocks of `P` lies in the
standard Levi. -/
theorem mem_standardLevi_of_offBlock_eq_zero (g : C.G)
    (h : ∀ w (i j : Fin n), (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock j →
      (C.matrixUnit g).val w i j = 0) : g ∈ C.standardLevi P := by
  rw [C.mem_standardLevi_iff]
  intro w
  let B := P.blocks w
  let x := MulEquiv.piUnits (C.matrixUnit g) w
  have hx : ∀ (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j)), i ≠ j →
      x (B.index i a) (B.index j b) = 0 := fun i j a b hij => h w _ _ (by
        rw [B.coordinateBlock_index_eq_label, B.coordinateBlock_index_eq_label]
        exact hij)
  let p : B.parabolic (C.unitary.B w) := ⟨x, (B.mem_parabolic_iff _ x).2 fun i j a b hji =>
    hx i j a b (ne_of_gt hji)⟩
  refine ⟨B.leviProjection _ p, ?_⟩
  ext y z
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective y
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective z
  change B.leviEmbedding _ (B.leviProjection _ p) (B.index i a) (B.index j b) =
    x (B.index i a) (B.index j b)
  by_cases hij : i = j
  · subst j
    rw [BlockShape.leviEmbedding_apply_same, BlockShape.leviProjection_apply]
  · rw [B.leviEmbedding_apply_ne _ _ a b hij, hx i j a b hij]

/-- The inverse multiplier as a scalar matrix. -/
private theorem scalarMatrix_inv_mul (x : C.G) :
    C.scalarMatrix ((C.multiplier x)⁻¹ : Sˣ) * C.scalarMatrix (C.multiplier x : S) = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

/-- A unit `h ∈ 1 + F⁻ 1` with `h⁻¹ g` block upper triangular for a similitude `g` is
unitary. -/
theorem mul_involution_eq_one_of_lower (x : C.G) (h : C.H)
    (hh : (h : C.unitary.R) - 1 ∈ C.oppositeRadicalFiltration P 1)
    (hq : ((h⁻¹ : C.H) : C.unitary.R) * C.matrixUnit x ∈ C.addRadicalFiltration P 0) :
    (h : C.unitary.R) * C.unitary.involution (h : C.unitary.R) = 1 := by
  let σ := C.unitary.involution
  let X : C.unitary.R := C.matrixUnit x
  let a : C.unitary.R := ((h⁻¹ : C.H) : C.unitary.R)
  let ν := C.scalarMatrix (C.multiplier x : S)
  have hF' := C.isNilpotentFiltration_oppositeRadicalFiltration P
  have hF := C.isNilpotentFiltration_radicalFiltration P
  have ha : a - 1 ∈ C.oppositeRadicalFiltration P 1 := hF'.units_inv_sub_one_mem hh
  have hσa : σ a - 1 ∈ C.oppositeRadicalFiltration P 1 := by
    rw [← involution_sub_one]
    exact C.involution_mem_oppositeRadicalFiltration P ha
  have h1 : a * σ a - 1 ∈ C.oppositeRadicalFiltration P 1 := hF'.mul_sub_one_mem ha hσa
  have hXX : X * σ X = ν := C.matrixUnit_mul_involution x
  have hQ : (a * X) * σ (a * X) = ν * (a * σ a) := by
    rw [Langlands.Shimura.AlgebraInvolution.apply_mul]
    calc a * X * (σ X * σ a) = a * (X * σ X) * σ a := by simp only [mul_assoc]
      _ = a * ν * σ a := by rw [hXX]
      _ = ν * (a * σ a) := by
        rw [show a * ν = ν * a from (Algebra.commutes (C.multiplier x : S) a).symm, mul_assoc]
  have h0 : a * σ a ∈ C.addRadicalFiltration P 0 := by
    have he : a * σ a = C.scalarMatrix ((C.multiplier x)⁻¹ : Sˣ) * ((a * X) * σ (a * X)) := by
      rw [hQ, ← mul_assoc, C.scalarMatrix_inv_mul x, one_mul]
    rw [he]
    exact hF.mul_mem (C.scalarMatrix_mem_radicalFiltration P _)
      (hF.mul_mem hq (C.involution_mem_radicalFiltration P hq))
  have haa : a * σ a = 1 := sub_eq_zero.mp (C.eq_zero_of_mem_radicalFiltration_zero P
    (sub_mem h0 (C.one_mem_radicalFiltration P)) h1)
  have hha : (h : C.unitary.R) * a = 1 := Units.mul_inv h
  have hσ : σ a * σ (h : C.unitary.R) = 1 := by
    rw [← Langlands.Shimura.AlgebraInvolution.apply_mul, hha,
      Langlands.Shimura.AlgebraInvolution.apply_one]
  calc (h : C.unitary.R) * σ h = (h : C.unitary.R) * (a * σ a) * σ h := by rw [haa, mul_one]
    _ = ((h : C.unitary.R) * a) * (σ a * σ h) := by simp only [mul_assoc]
    _ = 1 := by rw [hha, hσ, one_mul]

/-- A unit `h ∈ 1 + F 1` with `g h⁻¹` block lower triangular for a similitude `g` is
unitary. -/
theorem mul_involution_eq_one_of_upper (x : C.G) (h : C.H)
    (hh : (h : C.unitary.R) - 1 ∈ C.addRadicalFiltration P 1)
    (hq : (C.matrixUnit x : C.unitary.R) * ((h⁻¹ : C.H) : C.unitary.R) ∈
      C.oppositeRadicalFiltration P 0) :
    (h : C.unitary.R) * C.unitary.involution (h : C.unitary.R) = 1 := by
  let σ := C.unitary.involution
  let X : C.unitary.R := C.matrixUnit x
  let b : C.unitary.R := ((h⁻¹ : C.H) : C.unitary.R)
  let ν := C.scalarMatrix (C.multiplier x : S)
  have hF' := C.isNilpotentFiltration_oppositeRadicalFiltration P
  have hF := C.isNilpotentFiltration_radicalFiltration P
  have hb : b - 1 ∈ C.addRadicalFiltration P 1 := hF.units_inv_sub_one_mem hh
  have hσb : σ b - 1 ∈ C.addRadicalFiltration P 1 := by
    rw [← involution_sub_one]
    exact C.involution_mem_radicalFiltration P hb
  have h1 : σ b * b - 1 ∈ C.addRadicalFiltration P 1 := hF.mul_sub_one_mem hσb hb
  have hXX : X * σ X = ν := C.matrixUnit_mul_involution x
  have hXinv : ((C.matrixUnit x)⁻¹ : C.H) * X = (1 : C.unitary.R) := Units.inv_mul _
  have hσX : σ X * X = ν := by
    have hσ : σ X = (((C.matrixUnit x)⁻¹ : C.H) : C.unitary.R) * ν := by
      rw [← hXX, ← mul_assoc, hXinv, one_mul]
    rw [hσ, mul_assoc, show ν * X = X * ν from Algebra.commutes _ X, ← mul_assoc, hXinv,
      one_mul]
  have hQ : σ (X * b) * (X * b) = ν * (σ b * b) := by
    rw [Langlands.Shimura.AlgebraInvolution.apply_mul]
    calc σ b * σ X * (X * b) = σ b * (σ X * X) * b := by simp only [mul_assoc]
      _ = σ b * ν * b := by rw [hσX]
      _ = ν * (σ b * b) := by
        rw [show σ b * ν = ν * σ b from (Algebra.commutes (C.multiplier x : S) (σ b)).symm,
          mul_assoc]
  have h0 : σ b * b ∈ C.oppositeRadicalFiltration P 0 := by
    have he : σ b * b = C.scalarMatrix ((C.multiplier x)⁻¹ : Sˣ) * (σ (X * b) * (X * b)) := by
      rw [hQ, ← mul_assoc, C.scalarMatrix_inv_mul x, one_mul]
    rw [he]
    exact hF'.mul_mem (C.scalarMatrix_mem_oppositeRadicalFiltration P _)
      (hF'.mul_mem (C.involution_mem_oppositeRadicalFiltration P hq) hq)
  have hbb : σ b * b = 1 := sub_eq_zero.mp (C.eq_zero_of_mem_oppositeRadicalFiltration_zero P h1
    (sub_mem h0 (C.one_mem_oppositeRadicalFiltration P)))
  have hbh : b * (h : C.unitary.R) = 1 := Units.inv_mul h
  have hσbh : σ b = h := by
    calc σ b = σ b * (b * (h : C.unitary.R)) := by rw [hbh, mul_one]
      _ = (σ b * b) * h := by rw [mul_assoc]
      _ = h := by rw [hbb, one_mul]
  have hσh : σ (h : C.unitary.R) = b := by
    rw [← hσbh, Langlands.Shimura.AlgebraInvolution.apply_apply]
  rw [hσh]
  exact Units.mul_inv h

/-- A unit of the coefficient matrix algebra assembled from integral matrices with unit
determinants. -/
def integralUnits (A : ∀ w, Matrix (Fin n) (Fin n) (C.unitary.localData w).Integers)
    (hA : ∀ w, IsUnit (A w).det) : C.H where
  val w := (C.unitary.localData w).Integers.subtype.mapMatrix (A w)
  inv w := (C.unitary.localData w).Integers.subtype.mapMatrix (A w)⁻¹
  val_inv := by
    funext w
    change (C.unitary.localData w).Integers.subtype.mapMatrix (A w) *
      (C.unitary.localData w).Integers.subtype.mapMatrix (A w)⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv _ (hA w), map_one]
  inv_val := by
    funext w
    change (C.unitary.localData w).Integers.subtype.mapMatrix (A w)⁻¹ *
      (C.unitary.localData w).Integers.subtype.mapMatrix (A w) = 1
    rw [← map_mul, Matrix.nonsing_inv_mul _ (hA w), map_one]

/-- The coefficient matrix with the given integral components. -/
def integralMatrix (A : ∀ w, Matrix (Fin n) (Fin n) (C.unitary.localData w).Integers) :
    C.unitary.R :=
  fun w => (C.unitary.localData w).Integers.subtype.mapMatrix (A w)

theorem integralMatrix_apply (A : ∀ w, Matrix (Fin n) (Fin n) (C.unitary.localData w).Integers)
    (w : C.unitary.W) (i j : Fin n) :
    C.integralMatrix A w i j = (A w i j : C.unitary.B w) := rfl

theorem integralUnits_val (A : ∀ w, Matrix (Fin n) (Fin n) (C.unitary.localData w).Integers)
    (hA : ∀ w, IsUnit (A w).det) :
    ((C.integralUnits A hA : C.H) : C.unitary.R) = C.integralMatrix A := rfl

theorem integralMatrix_mul (A A' : ∀ w, Matrix (Fin n) (Fin n) (C.unitary.localData w).Integers) :
    C.integralMatrix A * C.integralMatrix A' = C.integralMatrix (A * A') := by
  funext w
  exact (map_mul (C.unitary.localData w).Integers.subtype.mapMatrix (A w) (A' w)).symm

theorem integralMatrix_sub_one
    (A : ∀ w, Matrix (Fin n) (Fin n) (C.unitary.localData w).Integers) :
    C.integralMatrix A - 1 = C.integralMatrix (A - 1) := by
  funext w
  change _ - 1 = (C.unitary.localData w).Integers.subtype.mapMatrix (A w - 1)
  rw [map_sub, map_one]
  rfl

theorem integralMatrix_entry_eq_zero
    {A : ∀ w, Matrix (Fin n) (Fin n) (C.unitary.localData w).Integers} {w : C.unitary.W}
    {i j : Fin n} (h : A w i j = 0) : C.integralMatrix A w i j = 0 := by
  rw [integralMatrix_apply, h]
  rfl

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Block elimination of an element of the standard Iwahori subgroup in one coefficient
factor. -/
theorem exists_componentLDU {g : C.G} (hg : g ∈ C.iwahori) (w : C.unitary.W) :
    ∃ L D U : Matrix (Fin n) (Fin n) (C.unitary.localData w).Integers,
      (∀ x y, ((P.blocks w).coordinateBlock x < (P.blocks w).coordinateBlock y → L x y = 0) ∧
        ((P.blocks w).coordinateBlock x = (P.blocks w).coordinateBlock y →
          L x y = (1 : Matrix (Fin n) (Fin n) _) x y) ∧
        ((P.blocks w).coordinateBlock y < (P.blocks w).coordinateBlock x →
          L x y ∈ IsLocalRing.maximalIdeal _)) ∧
      (∀ x y, (P.blocks w).coordinateBlock x ≠ (P.blocks w).coordinateBlock y → D x y = 0) ∧
      (∀ x y, ((P.blocks w).coordinateBlock y < (P.blocks w).coordinateBlock x → U x y = 0) ∧
        ((P.blocks w).coordinateBlock x = (P.blocks w).coordinateBlock y →
          U x y = (1 : Matrix (Fin n) (Fin n) _) x y)) ∧
      IsUnit L.det ∧ IsUnit U.det ∧
      ∀ x y, (((L * D * U) x y : (C.unitary.localData w).Integers) : C.unitary.B w) =
        (C.matrixUnit g).val w x y := by
  classical
  obtain ⟨hgK, hlow⟩ := hg
  have hint := (C.mem_K_iff_integral g).mp hgK
  let O := (C.unitary.localData w).Integers
  let X : Matrix (Fin n) (Fin n) O := fun i j => ⟨_, hint.1 w i j⟩
  let Y : Matrix (Fin n) (Fin n) O := fun i j => ⟨_, hint.2 w i j⟩
  have hxy : (C.matrixUnit g).val w * ((C.matrixUnit g)⁻¹).val w = 1 := by
    rw [← Pi.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Pi.one_apply]
  have hXY : X * Y = 1 := by
    ext a b
    have h := congrFun (congrFun hxy a) b
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply]
    push_cast
    rw [h]
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  have hdet : IsUnit X.det := Matrix.isUnit_det_of_right_inverse hXY
  have hlowX : ∀ x y, (P.blocks w).coordinateBlock y < (P.blocks w).coordinateBlock x →
      X x y ∈ IsLocalRing.maximalIdeal O := by
    intro x y hxy
    have hyx : y < x := by
      by_contra hc
      have h := (P.blocks w).coordinateBlock_mono (not_lt.mp hc)
      exact absurd hxy (not_lt.mpr (Fin.le_iff_val_le_val.mpr h))
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr (hlow w x y hyx)
  obtain ⟨L, D, U, hL, hD, hU, hM⟩ :=
    GeneralLinear.exists_blockLDU_of_isUnit_det _ rfl (P.blocks w).coordinateBlock X hdet hlowX
  have hdet' : IsUnit (L.det * D.det * U.det) := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, ← hM]
    exact hdet
  refine ⟨L, D, U, hL, hD, hU, isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hdet'),
    isUnit_of_mul_isUnit_right hdet', fun x y => ?_⟩
  rw [← hM]

/-- **Iwahori factorization** of the standard Iwahori subgroup along the standard parabolic
of shape `P`: every element is a product `l * m * u` of elements of the standard Iwahori
subgroup lying in the opposite radical, the standard Levi and the radical. -/
theorem iwahori_factor {g : C.G} (hg : g ∈ C.iwahori) :
    ∃ l ∈ C.iwahori ⊓ C.standardOppositeRadical P, ∃ m ∈ C.iwahori ⊓ C.standardLevi P,
      ∃ u ∈ C.iwahori ⊓ C.standardRadical P, g = l * m * u := by
  classical
  choose L D U hL hD hU hLu hUu hLDU using fun w => C.exists_componentLDU P hg w
  let lh : C.H := C.integralUnits L hLu
  let uh : C.H := C.integralUnits U hUu
  let Dm : C.unitary.R := C.integralMatrix D
  have hF := C.isNilpotentFiltration_radicalFiltration P
  have hF' := C.isNilpotentFiltration_oppositeRadicalFiltration P
  have hX : (C.matrixUnit g : C.unitary.R) = (lh : C.unitary.R) * Dm * (uh : C.unitary.R) := by
    change _ = C.integralMatrix L * C.integralMatrix D * C.integralMatrix U
    rw [C.integralMatrix_mul, C.integralMatrix_mul]
    funext w x y
    exact (hLDU w x y).symm
  have hl1 : (lh : C.unitary.R) - 1 ∈ C.oppositeRadicalFiltration P 1 := by
    change C.integralMatrix L - 1 ∈ _
    rw [C.integralMatrix_sub_one]
    refine (C.mem_oppositeRadicalFiltration P).mpr fun w i j h =>
      C.integralMatrix_entry_eq_zero ?_
    change L w i j - (1 : Matrix (Fin n) (Fin n) (C.unitary.localData w).Integers) i j = 0
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h' | h'
    · have hij : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ h'
      rw [(hL w i j).1 h', Matrix.one_apply_ne hij, sub_zero]
    · rw [(hL w i j).2.1 (Fin.ext h'), sub_self]
  have hl0 : (lh : C.unitary.R) ∈ C.oppositeRadicalFiltration P 0 :=
    (C.mem_oppositeRadicalFiltration P).mpr fun w i j h =>
      C.integralMatrix_entry_eq_zero ((hL w i j).1 h)
  have hD0 : Dm ∈ C.addRadicalFiltration P 0 :=
    (C.mem_radicalFiltration P).mpr fun w i j h =>
      C.integralMatrix_entry_eq_zero (hD w i j fun he => by
        have := congrArg Fin.val he
        omega)
  have hD0' : Dm ∈ C.oppositeRadicalFiltration P 0 :=
    (C.mem_oppositeRadicalFiltration P).mpr fun w i j h =>
      C.integralMatrix_entry_eq_zero (hD w i j fun he => by
        have := congrArg Fin.val he
        omega)
  have hu0 : (uh : C.unitary.R) ∈ C.addRadicalFiltration P 0 :=
    (C.mem_radicalFiltration P).mpr fun w i j h =>
      C.integralMatrix_entry_eq_zero ((hU w i j).1 h)
  have hu1 : (uh : C.unitary.R) - 1 ∈ C.addRadicalFiltration P 1 := by
    change C.integralMatrix U - 1 ∈ _
    rw [C.integralMatrix_sub_one]
    refine (C.mem_radicalFiltration P).mpr fun w i j h => C.integralMatrix_entry_eq_zero ?_
    change U w i j - (1 : Matrix (Fin n) (Fin n) (C.unitary.localData w).Integers) i j = 0
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h' | h'
    · have hij : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ h'
      rw [(hU w i j).1 h', Matrix.one_apply_ne hij, sub_zero]
    · rw [(hU w i j).2 (Fin.ext h'.symm), sub_self]
  have hq : ((lh⁻¹ : C.H) : C.unitary.R) * C.matrixUnit g ∈ C.addRadicalFiltration P 0 := by
    rw [hX, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
    exact hF.mul_mem hD0 hu0
  have hq' : (C.matrixUnit g : C.unitary.R) * ((uh⁻¹ : C.H) : C.unitary.R) ∈
      C.oppositeRadicalFiltration P 0 := by
    rw [hX, mul_assoc, Units.mul_inv, mul_one]
    exact hF'.mul_mem hl0 hD0'
  have hlu : (lh : C.unitary.R) * C.adjoint (lh : C.unitary.R) =
      algebraMap S C.unitary.R ((1 : Sˣ) : S) := by
    rw [Units.val_one, map_one]
    exact C.mul_involution_eq_one_of_lower P g lh hl1 hq
  have huu : (uh : C.unitary.R) * C.adjoint (uh : C.unitary.R) =
      algebraMap S C.unitary.R ((1 : Sˣ) : S) := by
    rw [Units.val_one, map_one]
    exact C.mul_involution_eq_one_of_upper P g uh hu1 hq'
  let lG : C.G := ⟨(lh, 1), (C.adjoint.mem_similitudes_iff _).mpr hlu⟩
  let uG : C.G := ⟨(uh, 1), (C.adjoint.mem_similitudes_iff _).mpr huu⟩
  have hlI : lG ∈ C.iwahori := by
    refine (C.mem_iwahori_iff lG).mpr ⟨(C.mem_K_iff_integral lG).mpr
      ⟨fun w i j => (L w i j).2, fun w i j => ((L w)⁻¹ i j).2⟩, fun w i j hij => ?_⟩
    change ValuativeRel.valuation (C.unitary.B w) (L w i j : C.unitary.B w) < 1
    rcases Nat.lt_or_eq_of_le ((P.blocks w).coordinateBlock_mono hij.le) with h' | h'
    · exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
        (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp ((hL w i j).2.2 h')))
    · rw [(hL w i j).2.1 (Fin.ext h'.symm), Matrix.one_apply_ne (ne_of_gt hij)]
      simp
  have huI : uG ∈ C.iwahori := by
    refine (C.mem_iwahori_iff uG).mpr ⟨(C.mem_K_iff_integral uG).mpr
      ⟨fun w i j => (U w i j).2, fun w i j => ((U w)⁻¹ i j).2⟩, fun w i j hij => ?_⟩
    change ValuativeRel.valuation (C.unitary.B w) (U w i j : C.unitary.B w) < 1
    rcases Nat.lt_or_eq_of_le ((P.blocks w).coordinateBlock_mono hij.le) with h' | h'
    · rw [(hU w i j).1 h']
      simp
    · rw [(hU w i j).2 (Fin.ext h'.symm), Matrix.one_apply_ne (ne_of_gt hij)]
      simp
  have hlN : lG ∈ C.standardOppositeRadical P := (C.mem_standardOppositeRadical_iff P lG).mpr hl1
  have huN : uG ∈ C.standardRadical P := (C.mem_standardRadical_iff P uG).mpr hu1
  refine ⟨lG, ⟨hlI, hlN⟩, lG⁻¹ * g * uG⁻¹, ⟨C.iwahori.mul_mem
    (C.iwahori.mul_mem (C.iwahori.inv_mem hlI) hg) (C.iwahori.inv_mem huI), ?_⟩, uG,
    ⟨huI, huN⟩, by group⟩
  have hm : (C.matrixUnit (lG⁻¹ * g * uG⁻¹) : C.unitary.R) = Dm := by
    have he : C.matrixUnit (lG⁻¹ * g * uG⁻¹) = lh⁻¹ * C.matrixUnit g * uh⁻¹ := by
      rw [map_mul, map_mul, map_inv, map_inv]
      rfl
    rw [he, Units.val_mul, Units.val_mul, hX]
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one]
  refine C.mem_standardLevi_of_offBlock_eq_zero P _ fun w i j hij => ?_
  rw [hm]
  exact C.integralMatrix_entry_eq_zero (hD w i j hij)

end Langlands.BaseChange.Unitary.SimilitudeModel
