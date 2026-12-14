import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateNorm
import Langlands.Shimura.PEL.HarrisKottwitzStableLocalUnits
import Langlands.Shimura.Coefficients.Algebraic
import Langlands.Algebra.BaseChangeElementCentralizer
import Langlands.JacquetLanglands.RegularDivisionParameters

/-! # Descent of the ordered norm to the regular field -/

open NumberField Langlands.Global
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open Langlands.CentralSimple
open AlgebraInvolution (changeCoefficients changeCoefficients_tmul changeCoefficients_id
  changeCoefficients_comp pointsMap_diagonalPoints)
open private AlgebraInvolution.underlyingUnit_isConj_of_isConj_pointsMap from
  Langlands.Shimura.PEL.HarrisKottwitzStableLocalUnits

section
variable {J A : Type} [Field J] [Algebra ℚ J] [Ring A] [Algebra ℚ A]

private def cyc (σ : J ≃ₐ[ℚ] J) (b : J ⊗[ℚ] A) (r : ℕ) :=
  ((List.range r).map fun i => changeCoefficients (σ ^ i).toAlgHom b).prod

private theorem cyc_succ (σ : J ≃ₐ[ℚ] J) (b : J ⊗[ℚ] A) (i : ℕ) :
    cyc σ b (i + 1) = cyc σ b i * changeCoefficients (σ ^ i).toAlgHom b := by
  simp [cyc, List.range_succ]

private theorem cyc_rotate (σ : J ≃ₐ[ℚ] J) (b : J ⊗[ℚ] A) (i : ℕ) :
    cyc σ b (i + 1) = b * changeCoefficients σ.toAlgHom (cyc σ b i) := by
  induction i with
  | zero =>
    rw [cyc_succ, pow_zero]
    change 1 * changeCoefficients (AlgHom.id ℚ J) b = b * changeCoefficients σ.toAlgHom 1
    rw [changeCoefficients_id, map_one, mul_one, one_mul]; rfl
  | succ i ih =>
    rw [cyc_succ]
    conv_lhs => rw [ih]
    rw [cyc_succ, map_mul, mul_assoc, ← AlgHom.comp_apply,
      ← changeCoefficients_comp, pow_succ']
    rfl

private theorem norm_in_centralizer (σ : J ≃ₐ[ℚ] J) (r : ℕ) (hσ : σ ^ r = 1)
    (a : A) (d : J ⊗[ℚ] A) (x : (J ⊗[ℚ] A)ˣ)
    (hx : x.val * ((1 : J) ⊗ₜ[ℚ] a) * x.inv = cyc σ d r) :
    ∃ b : J ⊗[ℚ] A, Commute ((1 : J) ⊗ₜ[ℚ] a) b ∧ cyc σ b r = (1 : J) ⊗ₜ[ℚ] a := by
  let b := x.inv * d * changeCoefficients σ.toAlgHom x.val
  have ht (i : ℕ) : cyc σ b i = x.inv * cyc σ d i * changeCoefficients (σ ^ i).toAlgHom x.val := by
    induction i with
    | zero =>
      rw [pow_zero]
      change 1 = x.inv * 1 * changeCoefficients (AlgHom.id ℚ J) x.val
      rw [changeCoefficients_id, mul_one]; exact x.inv_val.symm
    | succ i ih =>
      rw [cyc_succ, ih, cyc_succ, pow_succ]
      unfold b
      rw [map_mul, map_mul, ← AlgHom.comp_apply, ← changeCoefficients_comp]
      simp only [← mul_assoc]
      rw [mul_assoc (x.inv * cyc σ d i), ← map_mul, x.val_inv, map_one, mul_one]
      rfl
  have he : cyc σ b r = (1 : J) ⊗ₜ[ℚ] a := by
    rw [ht, hσ, ← hx]
    change _ * changeCoefficients (AlgHom.id ℚ J) x.val = _
    rw [changeCoefficients_id, AlgHom.id_apply, ← mul_assoc, ← mul_assoc, x.inv_val,
      one_mul, mul_assoc, x.inv_val, mul_one]
  refine ⟨b, ?_, he⟩
  have rot := (cyc_succ σ b r).symm.trans (cyc_rotate σ b r)
  rw [he, hσ, changeCoefficients_tmul, map_one] at rot
  change _ * changeCoefficients (AlgHom.id ℚ J) b = _ at rot
  rw [changeCoefficients_id] at rot
  exact rot

private theorem lift_norm (σ : J ≃ₐ[ℚ] J) (r : ℕ) (a : A) (S : Subalgebra ℚ A)
    (ha : a ∈ S) (hS : S = Subalgebra.centralizer ℚ {a})
    (b : J ⊗[ℚ] A) (hb : Commute ((1 : J) ⊗ₜ[ℚ] a) b) (he : cyc σ b r = (1 : J) ⊗ₜ[ℚ] a) :
    ∃ z : J ⊗[ℚ] S, cyc σ z r = (1 : J) ⊗ₜ[ℚ] (⟨a, ha⟩ : S) := by
  subst S
  let e := baseChangeElementCentralizer (F := ℚ) J a
  have hb' : b ∈ Subalgebra.centralizer J {((1 : J) ⊗ₜ[ℚ] a)} := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact hb
  obtain ⟨z, hz⟩ := e.surjective ⟨b, hb'⟩
  let j := Algebra.TensorProduct.map (AlgHom.id ℚ J) (Subalgebra.centralizer ℚ {a}).val
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  have hmap (i : ℕ) : j (changeCoefficients (σ ^ i).toAlgHom z) =
      changeCoefficients (σ ^ i).toAlgHom b := by
    rw [← show j z = b from congrArg Subtype.val hz]
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul s t => rfl
    | add u v hu hv => simp only [map_add, hu, hv]
  refine ⟨z, hj ?_⟩
  unfold cyc at he ⊢
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, hmap]
  exact he

end

set_option maxHeartbeats 800000 in
theorem virtualRegularFieldNorm
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier) : VirtualRegularFieldNormStatement D U t := by
  intro hD hreg hmatch
  let := D.divisionRingOfIsDivision hD
  let := D.finite
  let := D.central
  let : Module.Finite ℚ A := Module.Finite.trans K A
  let J := U.field.Carrier
  let σ := U.frobenius.restrictScalars ℚ
  let s := D.rationalInvolution
  let a := (s.underlyingUnit t.rational : A)
  let M := D.similitudeSubfield t.rational
  let : Field M := D.similitudeSubfieldField t.rational hD
  have hM : M.restrictScalars ℚ = Subalgebra.centralizer ℚ {a} := by
    ext x
    rw [Subalgebra.mem_centralizer_iff]
    constructor
    · intro hx
      rintro _ rfl
      exact congrArg Subtype.val (mul_comm (⟨a, Algebra.self_mem_adjoin_singleton _ _⟩ : M) ⟨x, hx⟩)
    · intro hx
      have hc : Commute x a := (hx a (Set.mem_singleton a)).symm
      obtain ⟨c, h⟩ := Langlands.JacquetLanglands.exists_sum_pow_of_commute_regular_division K A hreg hc
      rw [h]
      exact M.sum_mem fun i _ => M.smul_mem (M.pow_mem (Algebra.self_mem_adjoin_singleton _ _) _) _
  let e := U.embedding.restrictScalars ℚ
  let := e.toAlgebra
  let : IsScalarTower ℚ J (PadicAlgCl p) := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  have hm : IsConj (s.pointsMap e (s.diagonalPoints J t.rational))
      (s.pointsMap e (t.norm σ r)) := by
    rw [pointsMap_diagonalPoints]
    exact hmatch
  have hu := AlgebraInvolution.underlyingUnit_isConj_of_isConj_pointsMap s (k := J) (L := PadicAlgCl p) hm
  obtain ⟨x, hx⟩ := isConj_iff.mp hu
  have hs : σ ^ r = 1 := by
    ext y
    rw [AlgEquiv.coe_pow]
    change (⇑U.frobenius)^[r] y = y
    rw [← AlgEquiv.coe_pow, U.cyclic.pow_eq_one]
    rfl
  have hd (i : ℕ) : (t.norm σ i).val.1.val = cyc σ t.delta.val.1.val i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [KottwitzTriple.norm_succ, cyc_succ, ← ih]; rfl
  obtain ⟨b, hb, he⟩ := norm_in_centralizer σ r hs a t.delta.val.1.val x (by
    rw [← hd]; exact congrArg Units.val hx)
  exact lift_norm σ r a (M.restrictScalars ℚ) (Algebra.self_mem_adjoin_singleton K a) hM b hb he

end Langlands.Shimura.PEL.KottwitzPointCount
