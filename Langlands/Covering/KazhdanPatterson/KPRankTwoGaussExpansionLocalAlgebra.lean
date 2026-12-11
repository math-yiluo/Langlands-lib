import Langlands.Covering.KazhdanPatterson.KPSimpleResidueCoroot
import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Group.GL.Maps
import Langlands.GroupScheme.Rational.GeneralLinearCharacterMatrices

/-! # Unipotent, Weyl and torus elements in a central cover of `GL₂` -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit coe_transvectionUnit)
open GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

theorem fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

section Matrices

variable {F : Type u} [Field F]

theorem coe_upper (x : F) :
    (transvectionUnit fin2_zero_ne_one x : Matrix (Fin 2) (Fin 2) F) = !![1, x; 0, 1] := by
  rw [coe_transvectionUnit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]

theorem coe_lower (y : F) :
    (transvectionUnit fin2_zero_ne_one.symm y : Matrix (Fin 2) (Fin 2) F) = !![1, 0; y, 1] := by
  rw [coe_transvectionUnit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]

theorem coe_weyl : (GeneralLinear.permutation 2 F Fin.revPerm : Matrix (Fin 2) (Fin 2) F) =
    !![0, 1; 1, 0] := by
  ext i j
  rw [GeneralLinear.permutation_entry]
  fin_cases i <;> fin_cases j <;> simp [Fin.revPerm_apply]

theorem coe_diag (t : Fin 2 → Fˣ) :
    (diagonalMatrixUnits F t : Matrix (Fin 2) (Fin 2) F) = !![(t 0 : F), 0; 0, (t 1 : F)] := by
  rw [diagonalMatrixUnits_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The upper unipotent transvections as a homomorphism. -/
def upperTrans : Multiplicative F →* GeneralLinear 2 F where
  toFun x := transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x)
  map_one' := by
    apply Units.ext
    rw [coe_upper, Units.val_one, Matrix.one_fin_two]
    simp
  map_mul' x y := by
    apply Units.ext
    rw [Units.val_mul, coe_upper, coe_upper, coe_upper, Matrix.mul_fin_two]
    simp [add_comm]

/-- The lower unipotent transvections as a homomorphism. -/
def lowerTrans : Multiplicative F →* GeneralLinear 2 F where
  toFun x := transvectionUnit fin2_zero_ne_one.symm (Multiplicative.toAdd x)
  map_one' := by
    apply Units.ext
    rw [coe_lower, Units.val_one, Matrix.one_fin_two]
    simp
  map_mul' x y := by
    apply Units.ext
    rw [Units.val_mul, coe_lower, coe_lower, coe_lower, Matrix.mul_fin_two]
    simp [add_comm]

@[simp] theorem upperTrans_apply (x : Multiplicative F) :
    upperTrans x = transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x) := rfl

@[simp] theorem lowerTrans_apply (x : Multiplicative F) :
    lowerTrans x = transvectionUnit fin2_zero_ne_one.symm (Multiplicative.toAdd x) := rfl

theorem upper_inv (c : F) :
    (transvectionUnit fin2_zero_ne_one c)⁻¹ = transvectionUnit fin2_zero_ne_one (-c) :=
  (map_inv (upperTrans (F := F)) (Multiplicative.ofAdd c)).symm

theorem weyl_mul_weyl :
    GeneralLinear.permutation 2 F Fin.revPerm * GeneralLinear.permutation 2 F Fin.revPerm = 1 := by
  apply Units.ext
  rw [Units.val_mul, coe_weyl, Units.val_one, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp

theorem weyl_inv :
    (GeneralLinear.permutation 2 F Fin.revPerm)⁻¹ = GeneralLinear.permutation 2 F Fin.revPerm :=
  inv_eq_of_mul_eq_one_right weyl_mul_weyl

theorem diag_conj_upper (t : Fin 2 → Fˣ) (x : F) :
    diagonalMatrixUnits F t * transvectionUnit fin2_zero_ne_one x * (diagonalMatrixUnits F t)⁻¹ =
      transvectionUnit fin2_zero_ne_one ((t 0 : F) * x * ((t 1)⁻¹ : Fˣ)) := by
  rw [← map_inv]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_diag, coe_diag, coe_upper, coe_upper,
    Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
  have h0 := (t 0).ne_zero
  have h1 := (t 1).ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1]

theorem diag_conj_lower (t : Fin 2 → Fˣ) (y : F) :
    diagonalMatrixUnits F t * transvectionUnit fin2_zero_ne_one.symm y *
        (diagonalMatrixUnits F t)⁻¹ =
      transvectionUnit fin2_zero_ne_one.symm ((t 1 : F) * y * ((t 0)⁻¹ : Fˣ)) := by
  rw [← map_inv]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_diag, coe_diag, coe_lower, coe_lower,
    Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
  have h0 := (t 0).ne_zero
  have h1 := (t 1).ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1]

theorem weyl_conj_upper (y : F) :
    GeneralLinear.permutation 2 F Fin.revPerm * transvectionUnit fin2_zero_ne_one y *
        (GeneralLinear.permutation 2 F Fin.revPerm)⁻¹ =
      transvectionUnit fin2_zero_ne_one.symm y := by
  rw [weyl_inv]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_weyl, coe_upper, coe_lower, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  simp

theorem weyl_conj_diag (t : Fin 2 → Fˣ) :
    GeneralLinear.permutation 2 F Fin.revPerm * diagonalMatrixUnits F t *
        (GeneralLinear.permutation 2 F Fin.revPerm)⁻¹ =
      diagonalMatrixUnits F (t ∘ Fin.revPerm) := by
  rw [weyl_inv]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_weyl, coe_diag, coe_diag, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  simp [Fin.revPerm_apply]

end Matrices

variable {F A : Type u} [Field F] [CommGroup A] (τ : CentralTwoCocycle (GeneralLinear 2 F) A)

section Central

theorem eq_inl_left_of_projection {x : τ.Extension} (hx : projection τ x = 1) :
    x = inl τ x.left :=
  NormalizedTwoCocycle.Extension.ext rfl hx

theorem inl_commute (a : A) (y : τ.Extension) : Commute (inl τ a) y :=
  (Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center τ a) y).symm

/-- Two homomorphisms from a uniquely divisible group with the same projections coincide when
the coefficients are killed by `n` and the group is `n`-divisible. -/
theorem hom_ext_of_projection {M : Type*} [AddCommGroup M] (n : ℕ) (hA : ∀ a : A, a ^ n = 1)
    (hdiv : ∀ x : M, ∃ y : M, n • y = x) {f g : Multiplicative M →* τ.Extension}
    (h : ∀ x, projection τ (f x) = projection τ (g x)) : f = g := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨y, hy⟩ := hdiv (Multiplicative.toAdd x)
  have hx : x = Multiplicative.ofAdd y ^ n := by
    rw [← ofAdd_nsmul, hy, ofAdd_toAdd]
  set a := f (Multiplicative.ofAdd y) * (g (Multiplicative.ofAdd y))⁻¹
  have hq : projection τ a = 1 := by
    simp only [a, map_mul, map_inv, h, mul_inv_cancel]
  have hf : f (Multiplicative.ofAdd y) = inl τ a.left * g (Multiplicative.ofAdd y) := by
    rw [← eq_inl_left_of_projection τ hq, inv_mul_cancel_right]
  rw [hx, map_pow, map_pow, hf, (inl_commute τ _ _).mul_pow, ← map_pow, hA, map_one, one_mul]

end Central

section PowerLift

variable (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)

theorem ker_projection_le_center' : (projection τ).ker ≤ Subgroup.center τ.Extension := by
  intro x hx
  rw [eq_inl_left_of_projection τ (MonoidHom.mem_ker.mp hx)]
  exact CentralTwoCocycle.inl_mem_center τ _

include hA in
theorem ker_projection_pow' : ∀ z ∈ (projection τ).ker, z ^ n = 1 := by
  intro z hz
  rw [eq_inl_left_of_projection τ (MonoidHom.mem_ker.mp hz), ← map_pow, hA, map_one]

include hA in
/-- Lifts of two elements of a commutative subgroup of the base whose first one is an
`n`-th power of a lift up to a central factor commute. -/
theorem commute_of_pow_lift {a a₁ b : τ.Extension} (ha : projection τ (a₁ ^ n) = projection τ a)
    (hab : projection τ a₁ * projection τ b = projection τ b * projection τ a₁) : Commute a b := by
  obtain ⟨c, hcdef⟩ : ∃ c, c = a₁ * b * a₁⁻¹ * b⁻¹ := ⟨_, rfl⟩
  have hc : projection τ c = 1 := by
    simp only [hcdef, map_mul, map_inv, hab, mul_inv_cancel_right, mul_inv_cancel]
  have hcc : ∀ y, Commute c y := fun y => by
    rw [eq_inl_left_of_projection τ hc]; exact inl_commute τ _ y
  have h1 : a₁ * b * a₁⁻¹ = c * b := by rw [hcdef, inv_mul_cancel_right]
  have hconj : ∀ k : ℕ, a₁ ^ k * b * (a₁ ^ k)⁻¹ = c ^ k * b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a₁ ^ (k + 1) * b * (a₁ ^ (k + 1))⁻¹ = a₁ * (a₁ ^ k * b * (a₁ ^ k)⁻¹) * a₁⁻¹ := by
            rw [pow_succ', mul_inv_rev]; group
        _ = a₁ * (c ^ k * b) * a₁⁻¹ := by rw [ih]
        _ = c ^ k * (a₁ * b * a₁⁻¹) := by
            rw [show a₁ * (c ^ k * b) * a₁⁻¹ = (a₁ * c ^ k) * b * a₁⁻¹ by group,
              ← (Commute.pow_left (hcc a₁) k).eq]; group
        _ = c ^ (k + 1) * b := by rw [h1, ← mul_assoc, ← pow_succ]
  have hcn : c ^ n = 1 := by rw [eq_inl_left_of_projection τ hc, ← map_pow, hA, map_one]
  have hpow : Commute (a₁ ^ n) b := by
    have := hconj n
    rw [hcn, one_mul] at this
    exact (mul_inv_eq_iff_eq_mul.mp this)
  set z := (a₁ ^ n)⁻¹ * a
  have hz : projection τ z = 1 := by simp only [z, map_mul, map_inv, ha, inv_mul_cancel]
  have hza : a = a₁ ^ n * z := by simp only [z, mul_inv_cancel_left]
  rw [hza]
  exact hpow.mul_left (by rw [eq_inl_left_of_projection τ hz]; exact inl_commute τ _ b)

include hn hA in
/-- The `n`-th power of the section along the `n`-th part of a homomorphism to the base, a
homomorphic lift of that homomorphism. -/
def powerLiftHom (P : Multiplicative F →* GeneralLinear 2 F) : Multiplicative F →* τ.Extension where
  toFun x := sectionMap τ (P (Multiplicative.ofAdd ((n : F)⁻¹ * Multiplicative.toAdd x))) ^ n
  map_one' := by
    simp only [toAdd_one, mul_zero, ofAdd_zero, map_one]
    exact one_pow n
  map_mul' x y := by
    set a := sectionMap τ (P (Multiplicative.ofAdd ((n : F)⁻¹ * Multiplicative.toAdd x)))
    set b := sectionMap τ (P (Multiplicative.ofAdd ((n : F)⁻¹ * Multiplicative.toAdd y)))
    have hab : projection τ (a * b) = P (Multiplicative.ofAdd ((n : F)⁻¹ *
        Multiplicative.toAdd (x * y))) := by
      simp only [a, b, toAdd_mul, mul_add, ofAdd_add, map_mul,
        NormalizedTwoCocycle.Extension.projection_sectionMap]
    have h1 : sectionMap τ (P (Multiplicative.ofAdd ((n : F)⁻¹ *
        Multiplicative.toAdd (x * y)))) ^ n = (a * b) ^ n :=
      pow_eq_of_map_eq_of_central_kernel n (projection τ) (ker_projection_le_center' τ)
        (ker_projection_pow' τ n hA)
        (by rw [hab, NormalizedTwoCocycle.Extension.projection_sectionMap])
    have hcomm : Commute a b := by
      refine commute_of_pow_lift τ n hA (a₁ := sectionMap τ (P (Multiplicative.ofAdd
        ((n : F)⁻¹ * ((n : F)⁻¹ * Multiplicative.toAdd x))))) ?_ ?_
      · rw [map_pow, NormalizedTwoCocycle.Extension.projection_sectionMap, ← map_pow,
          ← ofAdd_nsmul, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
        rfl
      · simp only [b, NormalizedTwoCocycle.Extension.projection_sectionMap, ← map_mul,
          ← ofAdd_add, add_comm]
    change _ = a ^ n * b ^ n
    rw [h1, hcomm.mul_pow]

include hn in
theorem projection_powerLiftHom (P : Multiplicative F →* GeneralLinear 2 F) (x : Multiplicative F) :
    projection τ (powerLiftHom τ n hn hA P x) = P x := by
  change projection τ (sectionMap τ _ ^ n) = _
  rw [map_pow, NormalizedTwoCocycle.Extension.projection_sectionMap, ← map_pow, ← ofAdd_nsmul,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, ofAdd_toAdd]

include hn hA in
/-- The canonical lift of the upper unipotent subgroup. -/
abbrev upperHom : Multiplicative F →* τ.Extension := powerLiftHom τ n hn hA upperTrans

include hn hA in
/-- The canonical lift of the lower unipotent subgroup. -/
abbrev lowerHom : Multiplicative F →* τ.Extension := powerLiftHom τ n hn hA lowerTrans

theorem upperHom_apply (t : F) :
    upperHom τ n hn hA (Multiplicative.ofAdd t) = kpLocalPowerRootLift τ n fin2_zero_ne_one t := rfl

theorem lowerHom_apply (t : F) :
    lowerHom τ n hn hA (Multiplicative.ofAdd t) = kpLocalPowerRootLift τ n fin2_zero_ne_one.symm t := rfl

/-- The Weyl word `u(a) ū(-a⁻¹) u(a)` of the canonical unipotent lifts. -/
abbrev weylWord (a : Fˣ) : τ.Extension := kpLocalWeylRootLift τ n fin2_zero_ne_one a

include hn hA in
theorem weylWord_def (a : Fˣ) :
    weylWord τ n a = upperHom τ n hn hA (Multiplicative.ofAdd (a : F)) *
      (lowerHom τ n hn hA (Multiplicative.ofAdd (-((a⁻¹ : Fˣ) : F))) *
        upperHom τ n hn hA (Multiplicative.ofAdd (a : F))) := rfl

include hn hA in
theorem weylWord_one_mul_neg_one : weylWord τ n 1 * weylWord τ n (-1) = 1 := by
  rw [weylWord_def τ n hn hA, weylWord_def τ n hn hA]
  simp only [inv_one, Units.val_one, inv_neg, Units.val_neg]
  have h1 : upperHom τ n hn hA (Multiplicative.ofAdd (1 : F)) *
      upperHom τ n hn hA (Multiplicative.ofAdd (-1 : F)) = 1 := by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  have h2 : lowerHom τ n hn hA (Multiplicative.ofAdd (-1 : F)) *
      lowerHom τ n hn hA (Multiplicative.ofAdd (- -1 : F)) = 1 := by
    rw [← map_mul, ← ofAdd_add, neg_neg, neg_add_cancel, ofAdd_zero, map_one]
  calc _ = upperHom τ n hn hA (Multiplicative.ofAdd (1 : F)) *
        lowerHom τ n hn hA (Multiplicative.ofAdd (-1 : F)) *
        (upperHom τ n hn hA (Multiplicative.ofAdd (1 : F)) *
          upperHom τ n hn hA (Multiplicative.ofAdd (-1 : F))) *
        lowerHom τ n hn hA (Multiplicative.ofAdd (- -1 : F)) *
          upperHom τ n hn hA (Multiplicative.ofAdd (-1 : F)) := by group
    _ = upperHom τ n hn hA (Multiplicative.ofAdd (1 : F)) *
        (lowerHom τ n hn hA (Multiplicative.ofAdd (-1 : F)) *
          lowerHom τ n hn hA (Multiplicative.ofAdd (- -1 : F))) *
          upperHom τ n hn hA (Multiplicative.ofAdd (-1 : F)) := by rw [h1]; group
    _ = 1 := by rw [h2, mul_one, h1]

include hn in
theorem projection_upperHom (x : Multiplicative F) :
    projection τ (upperHom τ n hn hA x) =
      transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x) :=
  projection_powerLiftHom τ n hn hA upperTrans x

include hn in
theorem projection_lowerHom (x : Multiplicative F) :
    projection τ (lowerHom τ n hn hA x) =
      transvectionUnit fin2_zero_ne_one.symm (Multiplicative.toAdd x) :=
  projection_powerLiftHom τ n hn hA lowerTrans x

include hn hA in
theorem coe_projection_weylWord (a : Fˣ) :
    (projection τ (weylWord τ n a) : Matrix (Fin 2) (Fin 2) F) =
      !![0, (a : F); -((a⁻¹ : Fˣ) : F), 0] := by
  rw [weylWord_def τ n hn hA, map_mul, map_mul, projection_upperHom τ n hn hA,
    projection_lowerHom τ n hn hA, Units.val_mul, Units.val_mul, coe_upper, coe_lower,
    Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [toAdd_ofAdd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

include hn hA in
/-- The canonical coroot word lies over `diag(a, a⁻¹)`. -/
theorem projection_coroot (a : Fˣ) :
    projection τ (kpLocalCorootLift τ n fin2_zero_ne_one a) = diagonalMatrixUnits F ![a, a⁻¹] := by
  apply Units.ext
  change (projection τ (weylWord τ n a * weylWord τ n (-1)) : Matrix (Fin 2) (Fin 2) F) = _
  rw [map_mul, Units.val_mul, coe_projection_weylWord τ n hn hA,
    coe_projection_weylWord τ n hn hA, coe_diag, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The lift `W(-c) W(1)` of `diag(c, c⁻¹)`. -/
abbrev diagLift (c : Fˣ) : τ.Extension := weylWord τ n (-c) * weylWord τ n 1

include hn hA in
theorem projection_diagLift (c : Fˣ) :
    projection τ (diagLift τ n c) = diagonalMatrixUnits F ![c, c⁻¹] := by
  apply Units.ext
  rw [map_mul, Units.val_mul, coe_projection_weylWord τ n hn hA,
    coe_projection_weylWord τ n hn hA, coe_diag, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end PowerLift

section Unipotent

variable (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)

include hn in
theorem field_nsmul_surjective (x : F) : ∃ y : F, n • y = x :=
  ⟨(n : F)⁻¹ * x, by rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]⟩

variable (u : Multiplicative F →* τ.Extension)
  (hu : ∀ x, projection τ (u x) = transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))

include hn hA hu in
/-- A homomorphic lift of the upper unipotent subgroup is the canonical one. -/
theorem eq_upperHom : u = upperHom τ n hn hA :=
  hom_ext_of_projection τ n hA (field_nsmul_surjective n hn) fun x => by
    rw [hu, projection_powerLiftHom τ n hn]; rfl

include hn hA hu in
theorem apply_eq_powerRootLift (x : F) :
    u (Multiplicative.ofAdd x) = kpLocalPowerRootLift τ n fin2_zero_ne_one x := by
  rw [eq_upperHom τ n hn hA u hu]; rfl

/-- The lower unipotent lift obtained by conjugating with a Weyl lift. -/
def lowerLift (w₀ : τ.Extension) : Multiplicative F →* τ.Extension :=
  (MulAut.conj w₀).toMonoidHom.comp u

theorem lowerLift_apply (w₀ : τ.Extension) (y : Multiplicative F) :
    lowerLift τ u w₀ y = w₀ * u y * w₀⁻¹ := rfl

variable (w₀ : τ.Extension) (hw₀ : projection τ w₀ = GeneralLinear.permutation 2 F Fin.revPerm)

include hu hw₀ in
theorem projection_lowerLift (y : Multiplicative F) :
    projection τ (lowerLift τ u w₀ y) =
      transvectionUnit fin2_zero_ne_one.symm (Multiplicative.toAdd y) := by
  rw [lowerLift_apply, map_mul, map_mul, map_inv, hu, hw₀, weyl_conj_upper]

include hn hA hu hw₀ in
theorem lowerLift_eq_lowerHom : lowerLift τ u w₀ = lowerHom τ n hn hA :=
  hom_ext_of_projection τ n hA (field_nsmul_surjective n hn) fun x => by
    rw [projection_lowerLift τ u hu w₀ hw₀, projection_powerLiftHom τ n hn]; rfl

include hn hA hu hw₀ in
theorem lowerLift_eq_powerRootLift (y : F) :
    lowerLift τ u w₀ (Multiplicative.ofAdd y) =
      kpLocalPowerRootLift τ n fin2_zero_ne_one.symm y := by
  rw [lowerLift_eq_lowerHom τ n hn hA u hu w₀ hw₀]; rfl

include hw₀ in
/-- The square of a Weyl lift is central. -/
theorem projection_weyl_sq : projection τ (w₀ * w₀) = 1 := by
  rw [map_mul, hw₀, weyl_mul_weyl]

include hw₀ in
theorem weyl_sq_commute (y : τ.Extension) : Commute (w₀ * w₀) y := by
  rw [eq_inl_left_of_projection τ (projection_weyl_sq τ w₀ hw₀)]
  exact inl_commute τ _ y

include hn hA hu hw₀ in
theorem weylWord_eq (a : Fˣ) :
    weylWord τ n a = u (Multiplicative.ofAdd (a : F)) *
      (lowerLift τ u w₀ (Multiplicative.ofAdd (-((a⁻¹ : Fˣ) : F))) *
        u (Multiplicative.ofAdd (a : F))) := by
  rw [apply_eq_powerRootLift τ n hn hA u hu, lowerLift_eq_powerRootLift τ n hn hA u hu w₀ hw₀]
  rfl

include hn hA hu hw₀ in
/-- The Bruhat decomposition `w₀ u(z) = u(z⁻¹) (w(-z⁻¹) w₀) ū(z⁻¹)`. -/
theorem weyl_mul_upper (z : Fˣ) :
    w₀ * u (Multiplicative.ofAdd (z : F)) =
      u (Multiplicative.ofAdd ((z⁻¹ : Fˣ) : F)) * (weylWord τ n (-z⁻¹) * w₀) *
        lowerLift τ u w₀ (Multiplicative.ofAdd ((z⁻¹ : Fˣ) : F)) := by
  rw [weylWord_eq τ n hn hA u hu w₀ hw₀]
  have h1 : ((-z⁻¹ : Fˣ) : F) = -((z⁻¹ : Fˣ) : F) := Units.val_neg _
  have h2 : (-(((-z⁻¹ : Fˣ)⁻¹ : Fˣ) : F)) = (z : F) := by
    rw [inv_neg, inv_inv, Units.val_neg, neg_neg]
  rw [h1, h2, lowerLift_apply, lowerLift_apply]
  have hc := weyl_sq_commute τ w₀ hw₀ (u (Multiplicative.ofAdd (-((z⁻¹ : Fˣ) : F))))
  have hneg : u (Multiplicative.ofAdd ((z⁻¹ : Fˣ) : F)) *
      u (Multiplicative.ofAdd (-((z⁻¹ : Fˣ) : F))) = 1 := by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  have hneg' : u (Multiplicative.ofAdd (-((z⁻¹ : Fˣ) : F))) *
      u (Multiplicative.ofAdd ((z⁻¹ : Fˣ) : F)) = 1 := by
    rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
  calc w₀ * u (Multiplicative.ofAdd (z : F))
      = w₀ * u (Multiplicative.ofAdd (z : F)) * w₀⁻¹ * (w₀ * w₀) *
          (u (Multiplicative.ofAdd (-((z⁻¹ : Fˣ) : F))) *
            u (Multiplicative.ofAdd ((z⁻¹ : Fˣ) : F))) * w₀⁻¹ := by
        rw [hneg']; group
    _ = w₀ * u (Multiplicative.ofAdd (z : F)) * w₀⁻¹ *
          (u (Multiplicative.ofAdd (-((z⁻¹ : Fˣ) : F))) * (w₀ * w₀)) *
            u (Multiplicative.ofAdd ((z⁻¹ : Fˣ) : F)) * w₀⁻¹ := by
        rw [← hc.eq]; group
    _ = (u (Multiplicative.ofAdd ((z⁻¹ : Fˣ) : F)) *
          u (Multiplicative.ofAdd (-((z⁻¹ : Fˣ) : F)))) *
          (w₀ * u (Multiplicative.ofAdd (z : F)) * w₀⁻¹) *
            u (Multiplicative.ofAdd (-((z⁻¹ : Fˣ) : F))) * (w₀ * w₀) *
              u (Multiplicative.ofAdd ((z⁻¹ : Fˣ) : F)) * w₀⁻¹ := by
        rw [hneg]; group
    _ = _ := by group

end Unipotent

section Torus

variable (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
  (u : Multiplicative F →* τ.Extension)
  (hu : ∀ x, projection τ (u x) = transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))

include hn hA hu in
/-- Conjugation by an element over a diagonal matrix rescales the unipotent lift. -/
theorem conj_upper {m : τ.Extension} {t : Fin 2 → Fˣ}
    (hm : projection τ m = diagonalMatrixUnits F t) (x : F) :
    m * u (Multiplicative.ofAdd x) * m⁻¹ =
      u (Multiplicative.ofAdd ((t 0 : F) * x * ((t 1)⁻¹ : Fˣ))) := by
  let c : F := (t 0 : F) * ((t 1)⁻¹ : Fˣ)
  let s : Multiplicative F →* Multiplicative F :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft c)
  have h := hom_ext_of_projection τ n hA (field_nsmul_surjective n hn)
    (f := (MulAut.conj m).toMonoidHom.comp u) (g := u.comp s) (fun y => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
        map_inv, hu, hm, diag_conj_upper]
      congr 1
      simp only [s, c, AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.coe_mulLeft,
        toAdd_ofAdd]
      ring)
  have := DFunLike.congr_fun h (Multiplicative.ofAdd x)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
  rw [this]
  congr 1
  simp only [s, c, AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.coe_mulLeft,
    toAdd_ofAdd]
  ring_nf

variable (w₀ : τ.Extension) (hw₀ : projection τ w₀ = GeneralLinear.permutation 2 F Fin.revPerm)

include hn hA hu hw₀ in
theorem conj_lower {m : τ.Extension} {t : Fin 2 → Fˣ}
    (hm : projection τ m = diagonalMatrixUnits F t) (y : F) :
    m * lowerLift τ u w₀ (Multiplicative.ofAdd y) * m⁻¹ =
      lowerLift τ u w₀ (Multiplicative.ofAdd ((t 1 : F) * y * ((t 0)⁻¹ : Fˣ))) := by
  let c : F := (t 1 : F) * ((t 0)⁻¹ : Fˣ)
  let s : Multiplicative F →* Multiplicative F :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft c)
  have h := hom_ext_of_projection τ n hA (field_nsmul_surjective n hn)
    (f := (MulAut.conj m).toMonoidHom.comp (lowerLift τ u w₀))
    (g := (lowerLift τ u w₀).comp s) (fun z => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
        map_inv, projection_lowerLift τ u hu w₀ hw₀, hm, diag_conj_lower]
      congr 1
      simp only [s, c, AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.coe_mulLeft,
        toAdd_ofAdd]
      ring)
  have := DFunLike.congr_fun h (Multiplicative.ofAdd y)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
  rw [this]
  congr 1
  simp only [s, c, AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.coe_mulLeft,
    toAdd_ofAdd]
  ring_nf

include hn hA hu hw₀ in
/-- Conjugation by an element over a diagonal matrix rescales the Weyl word. -/
theorem conj_weylWord {m : τ.Extension} {t : Fin 2 → Fˣ}
    (hm : projection τ m = diagonalMatrixUnits F t) (a : Fˣ) :
    m * weylWord τ n a * m⁻¹ = weylWord τ n (t 0 * a * (t 1)⁻¹) := by
  rw [weylWord_eq τ n hn hA u hu w₀ hw₀, weylWord_eq τ n hn hA u hu w₀ hw₀]
  have hmul (x y z : τ.Extension) : m * (x * (y * z)) * m⁻¹ =
      (m * x * m⁻¹) * ((m * y * m⁻¹) * (m * z * m⁻¹)) := by group
  rw [hmul, conj_upper τ n hn hA u hu hm, conj_lower τ n hn hA u hu w₀ hw₀ hm]
  have e1 : (t 0 : F) * (a : F) * ((t 1)⁻¹ : Fˣ) = ((t 0 * a * (t 1)⁻¹ : Fˣ) : F) := by
    simp [Units.val_mul]
  have e2 : (t 1 : F) * (-((a⁻¹ : Fˣ) : F)) * ((t 0)⁻¹ : Fˣ) =
      -(((t 0 * a * (t 1)⁻¹)⁻¹ : Fˣ) : F) := by
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_neg, neg_mul]
    ring
  rw [e1, e2]

end Torus

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
