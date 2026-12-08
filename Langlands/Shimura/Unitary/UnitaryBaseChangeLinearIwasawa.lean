import Langlands.Shimura.Unitary.UnitarySphericalFundamentalLemma
import Langlands.Shimura.Unitary.KottwitzTorusLattice
import Langlands.Shimura.PEL.RightFrame.HarrisClozelGoodPrimeRoots
import Langlands.Shimura.Satake.IwasawaSatake
import Langlands.Group.GL.CartanProof

/-! # Iwasawa exponents for the product of general linear groups

See `UnitaryBaseChangeLinearIwasawa.md`.
-/

noncomputable section

open NumberField IsDedekindDomain.HeightOneSpectrum
open scoped Valued WithZero

set_option autoImplicit false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open KottwitzUnramified SatakeAlgebra
open Langlands.Global.AdelicFunctoriality (FinitePlacesAbove)

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n p : ℕ} [Fact p.Prime]

local notation "vₚ" => rationalPrimePlace p
local notation "L" => LinearPoints K n p
local notation "J" => linearLevel K n p
local notation "M" => MatrixProduct K vₚ n

variable (K n p) in
/-- The product of upper triangular subgroups of the local general linear factors. -/
def linearBorel : Subgroup L where
  carrier := {g | IsUpper K vₚ n (g : M)}
  one_mem' := isUpper_one
  mul_mem' := IsUpper.mul
  inv_mem' := IsUpper.inv

local notation "B" => linearBorel K n p

/-- Evaluation of a unit of the product ring in the matrix ring at a place. -/
def linearFactor (w : FinitePlacesAbove K vₚ) : L →* Matrix.GeneralLinearGroup (Fin n) (w.1.adicCompletion K) :=
  Units.map (Pi.evalRingHom _ w).toMonoidHom

omit [IsTotallyComplex K] in
@[simp] theorem linearFactor_val (w : FinitePlacesAbove K vₚ) (g : L) :
    (linearFactor w g).val = (g : M) w := rfl

/-- Integral right corrections can be chosen in each factor separately. -/
theorem exists_linear_mul_mem_borel (g : L) : ∃ k ∈ J, g * k ∈ B := by
  choose k hk hb using fun w : FinitePlacesAbove K vₚ =>
    GeneralLinear.Iwasawa.exists_mul_upperTriangular Valued.v n (linearFactor w g)
  let u : L := MulEquiv.piUnits.symm k
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · intro w i j
    exact GeneralLinear.Cartan.entry_mem_of_mem (hk w) i j
  · intro w i j
    exact GeneralLinear.Cartan.entry_mem_of_mem (inv_mem (hk w)) i j
  · exact hb

/-- The diagonal part of an upper triangular point, as a group homomorphism. -/
def linearDiagonal : B →* L where
  toFun b := diagUnit (b : L) b.2
  map_one' := Units.ext diagPart_one
  map_mul' b b' := Units.ext (diagPart_mul_of_isUpper b.2 b'.2)

private theorem diag_mul {b b' : L} (hb : b ∈ B) (hb' : b' ∈ B)
    (w : FinitePlacesAbove K vₚ) (i : Fin n) :
    ((b * b' : L) : M) w i i = (b : M) w i i * (b' : M) w i i := by
  have h := congrArg (fun x : M => x w i i) (diagPart_mul_of_isUpper hb hb')
  simpa only [Units.val_mul, diagPart, Pi.mul_apply, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq]
    using h

private theorem diag_mul_inv {b : L} (hb : b ∈ B) (w : FinitePlacesAbove K vₚ) (i : Fin n) :
    (b : M) w i i * ((b⁻¹ : L) : M) w i i = 1 := by
  rw [← diag_mul hb (inv_mem hb), mul_inv_cancel]
  simp

private theorem diag_ne_zero {b : L} (hb : b ∈ B) (w : FinitePlacesAbove K vₚ) (i : Fin n) :
    (b : M) w i i ≠ 0 := by
  intro h
  have e := diag_mul_inv hb w i
  rw [h, zero_mul] at e
  exact zero_ne_one e

/-- The exponent of an upper triangular point is the tuple of diagonal orders. -/
def linearBorelOrder : B →* Multiplicative (Exponents K n p) where
  toFun b := Multiplicative.ofAdd fun w i => -WithZero.log (Valued.v ((b.1 : M) w i i))
  map_one' := by
    change (fun w i => -WithZero.log (Valued.v ((1 : M) w i i))) = 0
    ext w i
    simp
  map_mul' b b' := by
    change (fun w i => -WithZero.log (Valued.v (((b.1 * b'.1 : L) : M) w i i))) = _
    ext w i
    change -WithZero.log (Valued.v (((b.1 * b'.1 : L) : M) w i i)) =
      -WithZero.log (Valued.v ((b.1 : M) w i i)) + -WithZero.log (Valued.v ((b'.1 : M) w i i))
    have hb : Valued.v ((b.1 : M) w i i) ≠ 0 := (map_ne_zero _).mpr (diag_ne_zero b.2 w i)
    have hb' : Valued.v ((b'.1 : M) w i i) ≠ 0 := (map_ne_zero _).mpr (diag_ne_zero b'.2 w i)
    rw [diag_mul b.2 b'.2, map_mul, WithZero.log_mul hb hb', neg_add]

private theorem linearBorelOrder_level (b : B) (hb : b.1 ∈ J) :
    linearBorelOrder b = 1 := by
  change (fun w i => -WithZero.log (Valued.v ((b.1 : M) w i i))) = 0
  ext w i
  have h₁ : Valued.v ((b.1 : M) w i i) ≤ 1 := hb.1 w i i
  have h₂ : Valued.v (((b.1⁻¹ : L) : M) w i i) ≤ 1 := hb.2 w i i
  have hm := congrArg Valued.v (diag_mul_inv b.2 w i)
  rw [map_mul, map_one] at hm
  have hv : Valued.v ((b.1 : M) w i i) = 1 := le_antisymm h₁ <| by
    calc
      1 = _ := hm.symm
      _ ≤ Valued.v ((b.1 : M) w i i) * 1 := by gcongr
      _ = _ := mul_one _
  simp [hv]

private theorem linearBorelOrder_indep {g k₁ k₂ : L} (hk₁ : k₁ ∈ J) (hk₂ : k₂ ∈ J)
    (h₁ : g * k₁ ∈ B) (h₂ : g * k₂ ∈ B) :
    linearBorelOrder ⟨g * k₁, h₁⟩ = linearBorelOrder ⟨g * k₂, h₂⟩ := by
  let b₁ : B := ⟨g * k₁, h₁⟩
  let b₂ : B := ⟨g * k₂, h₂⟩
  have he : (b₁⁻¹ * b₂ : B).1 = k₁⁻¹ * k₂ := by
    change (g * k₁)⁻¹ * (g * k₂) = _
    group
  have h := linearBorelOrder_level (b₁⁻¹ * b₂) (he ▸ mul_mem (inv_mem hk₁) hk₂)
  rw [map_mul, map_inv, inv_mul_eq_one] at h
  exact h

private def linearBorelRep (g : L) : B :=
  ⟨g * (exists_linear_mul_mem_borel g).choose, (exists_linear_mul_mem_borel g).choose_spec.2⟩

private theorem linearBorelOrder_rep {g k : L} (hk : k ∈ J) (hb : g * k ∈ B) :
    linearBorelOrder (linearBorelRep g) = linearBorelOrder ⟨g * k, hb⟩ :=
  linearBorelOrder_indep (exists_linear_mul_mem_borel g).choose_spec.1 hk
    (exists_linear_mul_mem_borel g).choose_spec.2 hb

/-- The diagonal orders define an Iwasawa valuation of the linear group. -/
def linearChartValuation : IwasawaValuation J B (Exponents K n p) where
  toFun g := (linearBorelOrder (linearBorelRep g)).toAdd
  map_mul_mem g k hk := by
    obtain ⟨l, hl, hgl⟩ := exists_linear_mul_mem_borel g
    have hb : (g * k) * (k⁻¹ * l) ∈ B := by simpa [mul_assoc] using hgl
    rw [linearBorelOrder_rep (mul_mem (inv_mem hk) hl) hb, linearBorelOrder_rep hl hgl]
    congr 2
    simp [mul_assoc]
  map_mem_mul b g hb := by
    obtain ⟨k, hk, hgk⟩ := exists_linear_mul_mem_borel g
    have hbgk : b * g * k ∈ B := by rw [mul_assoc]; exact mul_mem hb hgk
    rw [linearBorelOrder_rep hk hbgk, linearBorelOrder_rep (one_mem J) (by rwa [mul_one]),
      linearBorelOrder_rep hk hgk]
    have he : (⟨b * g * k, hbgk⟩ : B) = (⟨b * 1, by simpa using hb⟩ : B) * ⟨g * k, hgk⟩ :=
      Subtype.ext (by simp [mul_assoc])
    rw [he, map_mul]
    rfl
  exists_mul_eq g := by
    obtain ⟨k, hk, hb⟩ := exists_linear_mul_mem_borel g
    exact ⟨g * k, hb, k⁻¹, inv_mem hk, mul_inv_cancel_right _ _⟩

/-- The linear Iwasawa valuation reads the diagonal valuations on the Borel subgroup. -/
theorem linearChartValuation_borel (b : B) :
    linearChartValuation b.1 = (linearBorelOrder b).toAdd := by
  change (linearBorelOrder (linearBorelRep b.1)).toAdd = _
  rw [linearBorelOrder_rep (one_mem J) (by simp [b.2])]
  congr 2
  simp

/-- The published diagonal-power relation holds on the cocharacter matrices. -/
theorem isDiagonalPower_cocharMatrixUnit (a : Exponents K n p) :
    IsDiagonalPower a (cocharMatrixUnit K vₚ n a) := by
  intro w
  simp only [cocharMatrixUnit_val, Units.val_zpow_eq_zpow_val, primeUnit, Units.val_mk0,
    KottwitzDual.residuePrime_rationalPrimePlace']

private theorem isUpper_diagonalPower {a : Exponents K n p} {t : L} (ht : IsDiagonalPower a t) :
    t ∈ B := fun w => ht w ▸ Matrix.blockTriangular_diagonal _

private theorem linearBorelOrder_diagonalPower (hp : IsUnramifiedAt vₚ K)
    {a : Exponents K n p} {t : L} (ht : IsDiagonalPower a t) :
    (linearBorelOrder ⟨t, isUpper_diagonalPower ht⟩).toAdd = a := by
  ext w i
  have hv := valued_primeUnit_zpow w (hp w) (a w i)
  simp only [Units.val_zpow_eq_zpow_val, primeUnit, Units.val_mk0,
    KottwitzDual.residuePrime_rationalPrimePlace'] at hv
  change -WithZero.log (Valued.v ((t : M) w i i)) = a w i
  rw [ht w, Matrix.diagonal_apply_eq, hv, WithZero.log_exp, neg_neg]

/-- An exponent read from a diagonal and a unipotent representative is the Iwasawa valuation. -/
theorem linearChartValuation_eq_of_isLinearIwasawaExponent (hp : IsUnramifiedAt vₚ K)
    {q : L ⧸ J} {a : Exponents K n p} (h : IsLinearIwasawaExponent K n p q a) :
    linearChartValuation.coset q = a := by
  obtain ⟨t, u, ht, hu, rfl⟩ := h
  let t' : B := ⟨t, isUpper_diagonalPower ht⟩
  let u' : B := ⟨u, hu.2⟩
  have hu' : linearBorelOrder u' = 1 := by
    change (fun w i => -WithZero.log (Valued.v ((u : M) w i i))) = 0
    ext w i
    simp [hu.1 w i]
  rw [IwasawaValuation.coset_mk, show t * u = (t' * u').1 from rfl, linearChartValuation_borel,
    map_mul, hu', mul_one]
  exact linearBorelOrder_diagonalPower hp ht

private theorem linearDiagonal_id {b : B} (h : ∀ w, ((b.1 : M) w).IsDiag) :
    linearDiagonal b = b.1 := Units.ext (funext fun w => (h w).diagonal_diag)

private theorem cocharMatrixUnit_borel (a : Exponents K n p) : cocharMatrixUnit K vₚ n a ∈ B :=
  isUpper_diagonalPower (isDiagonalPower_cocharMatrixUnit a)

private theorem linearBorelFactorization (hp : IsUnramifiedAt vₚ K) (b : B) :
    ∃ (u k : L), IsUpperUnipotent u ∧ k ∈ J ∧
      cocharMatrixUnit K vₚ n (linearBorelOrder b).toAdd * u * k = b.1 := by
  let a := (linearBorelOrder b).toAdd
  let t : B := ⟨cocharMatrixUnit K vₚ n a, cocharMatrixUnit_borel a⟩
  let d : B := ⟨linearDiagonal b, isUpper_diagPart _⟩
  let k := t⁻¹ * d
  let u := t⁻¹ * b * k⁻¹
  have htD : linearDiagonal t = t.1 := linearDiagonal_id (fun w => by
    change ((cocharMatrixUnit K vₚ n a : M) w).IsDiag
    rw [cocharMatrixUnit_val]
    exact Matrix.isDiag_diagonal _)
  have hdD : linearDiagonal d = d.1 := linearDiagonal_id (fun _ => Matrix.isDiag_diagonal _)
  have hkD : linearDiagonal k = k.1 := by
    rw [show k = t⁻¹ * d from rfl, map_mul, map_inv, htD, hdD]
    rfl
  have huD : linearDiagonal u = 1 := by
    rw [show u = t⁻¹ * b * k⁻¹ from rfl, map_mul, map_mul, map_inv, map_inv, htD, hkD]
    change t.1⁻¹ * d.1 * (t.1⁻¹ * d.1)⁻¹ = 1
    exact mul_inv_cancel _
  have hkdiag : ∀ w, ((k.1 : M) w).IsDiag := by
    have h := (Units.ext_iff.mp hkD).symm
    change (k.1 : M) = diagPart K vₚ n (k.1 : M) at h
    intro w
    rw [h]
    exact Matrix.isDiag_diagonal _
  have hval (w : FinitePlacesAbove K vₚ) (i : Fin n) : Valued.v ((k.1 : M) w i i) = 1 := by
    have hv := valued_primeUnit_zpow w (hp w) (-a w i)
    have ht : (((t.1⁻¹ : L) : M) w i i) =
        ((primeUnit vₚ w ^ (-a w i) : (w.1.adicCompletion K)ˣ) : w.1.adicCompletion K) :=
      Matrix.diagonal_apply_eq _ _
    change Valued.v (((t.1⁻¹ * d.1 : L) : M) w i i) = 1
    rw [diag_mul (inv_mem t.2) d.2, ht, map_mul, hv, neg_neg]
    have hb : Valued.v ((b.1 : M) w i i) ≠ 0 := (map_ne_zero _).mpr (diag_ne_zero b.2 w i)
    change WithZero.exp (-WithZero.log (Valued.v ((b.1 : M) w i i))) *
      Valued.v ((diagPart K vₚ n (b.1 : M)) w i i) = 1
    simp only [diagPart_apply, ↓reduceIte, WithZero.exp_neg, WithZero.exp_log hb, inv_mul_cancel₀ hb]
  refine ⟨u.1, k.1, ⟨?_, u.2⟩, ?_, ?_⟩
  · intro w i
    have e := congrArg (fun x : L => (x : M) w i i) huD
    simpa [linearDiagonal, diagUnit, diagPart] using e
  · obtain ⟨hU, hL⟩ := (isUpper_and_isLower_iff (k.1 : M)).mpr hkdiag
    exact diag_unit_mem_units k.1 hU hL hval
  · change t.1 * (t.1⁻¹ * b.1 * k.1⁻¹) * k.1 = b.1
    group

/-- The diagonal orders on the product of general linear factors meet the coset specification. -/
def linearIwasawaExponents (hp : IsUnramifiedAt vₚ K) : LinearIwasawaExponents K n p where
  exponent := linearChartValuation.coset
  exponent_spec q a := by
    constructor
    · induction q using QuotientGroup.induction_on with
      | H g =>
        intro ha
        obtain ⟨k, hk, hb⟩ := exists_linear_mul_mem_borel g
        obtain ⟨u, l, hu, hl, he⟩ := linearBorelFactorization hp ⟨g * k, hb⟩
        have hv : linearChartValuation g = (linearBorelOrder ⟨g * k, hb⟩).toAdd := by
          rw [← linearChartValuation.map_mul_mem g k hk, linearChartValuation_borel ⟨g*k,hb⟩]
        rw [IwasawaValuation.coset_mk, hv] at ha
        refine ⟨cocharMatrixUnit K vₚ n a, u, isDiagonalPower_cocharMatrixUnit a, hu, ?_⟩
        subst a
        calc
          (g : L ⧸ J) = ((g * k : L) : L ⧸ J) := (QuotientGroup.mk_mul_of_mem g hk).symm
          _ = ((cocharMatrixUnit K vₚ n _ * u * l : L) : L ⧸ J) :=
            congrArg (fun x : L => (x : L ⧸ J)) he.symm
          _ = _ := QuotientGroup.mk_mul_of_mem _ hl
    · exact linearChartValuation_eq_of_isLinearIwasawaExponent hp

end Langlands.Shimura.UnitaryFundamentalLemma
