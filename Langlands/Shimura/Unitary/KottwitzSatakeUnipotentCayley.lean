import Langlands.Shimura.Unitary.KottwitzSatakeUnipotent
import Langlands.Shimura.Unitary.KottwitzCayleyGroupLaw
import Mathlib.Algebra.Ring.GeomSum

/-! # Cayley coordinates on the upper unipotent subgroup -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

local notation "R" => S ⊗[ℚ] A
local notation "G" => σ.rationalInvolution.Points S
local notation "ρ" => σ.rationalInvolution.baseChange S
local notation "F" => upperTensorFiltration C e
local notation "U" => upperUnipotentGroup C e

/-- The strict upper skew space for the Cayley chart. -/
def upperSkewTensor : Submodule S R :=
  F 1 ⊓ ((ρ).linear + LinearMap.id).ker

theorem mem_upperSkewTensor_iff {x : R} :
    x ∈ upperSkewTensor C e ↔ x ∈ F 1 ∧ ρ x = -x := by
  simp only [upperSkewTensor, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply,
    LinearMap.id_apply, eq_neg_iff_add_eq_zero]

theorem upperTensorFiltration_anti {a b : ℕ} (h : a ≤ b) : F b ≤ F a :=
  fun _ hx i k l hkl => hx i k l (by omega)

theorem one_mem_upperTensorFiltration : (1 : R) ∈ F 0 := by
  intro i k l h
  change l.val < k.val + 0 at h
  rw [map_one, Pi.one_apply, Matrix.one_apply_ne]
  intro he
  subst l
  omega

theorem pow_mem_upperTensorFiltration {x : R} (hx : x ∈ F 1) (d : ℕ) :
    x ^ d ∈ F d := by
  induction d with
  | zero => simpa only [pow_zero] using one_mem_upperTensorFiltration C e
  | succ d hd => rw [pow_succ]; exact mul_mem_upperTensorFiltration C e hd hx

theorem pow_eq_zero_of_mem_upperTensorFiltration {x : R} (hx : x ∈ F 1) : x ^ n = 0 := by
  apply C.coordinatesOver_injective e
  rw [map_zero]
  funext i
  ext k l
  exact pow_mem_upperTensorFiltration C e hx n i k l (by have := l.isLt; omega)

private def geomSeries (n : ℕ) (x : R) : R :=
  ∑ j ∈ Finset.range n, x ^ j

private theorem geomSeries_mem {x : R} (hx : x ∈ F 1) :
    geomSeries n x ∈ F 0 := by
  exact Submodule.sum_mem _ fun d _ =>
    upperTensorFiltration_anti C e (Nat.zero_le d) (pow_mem_upperTensorFiltration C e hx d)

private theorem geomSeries_mul {x : R} (hx : x ∈ F 1) :
    geomSeries n x * (1 - x) = 1 := by
  rw [geomSeries, geom_sum_mul_neg, pow_eq_zero_of_mem_upperTensorFiltration C e hx, sub_zero]

private theorem mul_geomSeries {x : R} (hx : x ∈ F 1) :
    (1 - x) * geomSeries n x = 1 := by
  rw [geomSeries, mul_neg_geom_sum, pow_eq_zero_of_mem_upperTensorFiltration C e hx, sub_zero]

theorem unipotent_tensor_sub_one_mem_iff {g : G} :
    (g.1.1 : R) - 1 ∈ F 1 ↔
      (∀ i k, pointMatrices C e g i k k = 1) ∧
      ∀ i (k l : Fin n), l < k → pointMatrices C e g i k l = 0 := by
  change (∀ i (k l : Fin n), l.val < k.val + 1 →
    C.coordinatesOver e ((g.1.1 : R) - 1) i k l = 0) ↔ _
  simp only [map_sub, map_one, Pi.sub_apply, Pi.one_apply, Matrix.sub_apply, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun i k => (h i k k (by omega)).trans (Matrix.one_apply_eq k),
      fun i k l hl => (h i k l (by change l.val < k.val at hl; omega)).trans
        (Matrix.one_apply_ne hl.ne')⟩
  · rintro ⟨hd, hl⟩ i k l h
    rcases eq_or_lt_of_le (show l ≤ k from by change l.val ≤ k.val; omega) with he | hlt
    · subst l
      rw [Matrix.one_apply_eq]
      exact hd i k
    · rw [Matrix.one_apply_ne hlt.ne']
      exact hl i k l hlt

theorem unipotent_tensor_sub_one_mem (g : U) : ((g : G).1.1 : R) - 1 ∈ F 1 :=
  (unipotent_tensor_sub_one_mem_iff C e).mpr ((mem_upperUnipotentGroup_iff C e).mp g.2).2

variable [CharZero S]

private theorem exists_unipotent_cayley (x : upperSkewTensor C e) :
    ∃ g : U, ((g : G).1.1 : R) * (1 - (x : R)) = 1 + (x : R) := by
  obtain ⟨hx, hρ⟩ := (mem_upperSkewTensor_iff C e).mp x.2
  have hunit : IsUnit (1 - (x : R)) :=
    ⟨⟨1 - (x : R), geomSeries n (x : R), mul_geomSeries C e hx, geomSeries_mul C e hx⟩, rfl⟩
  have ht : IsCentralizerTangent (AlgHom.id ℚ S) (1 : G) (ofCayley (x : R) 1) := by
    change (2 : S) • (x : R) + algebraMap S R (1 - 1) +
      ρ ((2 : S) • (x : R) + algebraMap S R (1 - 1)) = algebraMap S R (2 * (1 - 1)) ∧ _
    constructor
    · change _ + (ρ).linear _ = _
      change (ρ).linear (x : R) = -(x : R) at hρ
      simp only [sub_self, map_zero, add_zero, mul_zero, map_smul, hρ, smul_neg, add_neg_cancel]
    · change (1 : R) * AlgebraInvolution.changeCoefficients (AlgHom.id ℚ S)
        (ofCayley (x : R) 1).1 = (ofCayley (x : R) 1).1 * 1 ∧ _
      simp [AlgebraInvolution.changeCoefficients_id]
  obtain ⟨g, -, hg⟩ := exists_isCayleyPoint ht (by simpa only [cayleyT_ofCayley] using hunit)
    (by rw [cayleyS_ofCayley]; exact one_ne_zero)
  have hrel : (g.1.1 : R) * (1 - (x : R)) = 1 + (x : R) := by
    simpa only [cayleyT_ofCayley, cayleyS_ofCayley, one_smul] using hg.rel
  have hval : (g.1.1 : R) = (1 + (x : R)) * geomSeries n (x : R) := by
    rw [← hrel, mul_assoc, mul_geomSeries C e hx, mul_one]
  have hm : AlgebraInvolution.Points.multiplier σ.rationalInvolution S g = 1 := by
    apply Units.ext
    change (g.1.2 : S) = 1
    simpa only [cayleyS_ofCayley, one_pow] using hg.mult
  have hstrict : (g.1.1 : R) - 1 ∈ F 1 := by
    have hdiff : (g.1.1 : R) - 1 = ((1 + (x : R)) - (1 - (x : R))) * geomSeries n (x : R) := by
      rw [sub_mul, hval, mul_geomSeries C e hx]
    have hd : (1 + (x : R)) - (1 - (x : R)) = (x : R) + (x : R) := by abel
    rw [hdiff, hd]
    simpa only [add_zero] using
      mul_mem_upperTensorFiltration C e ((F 1).add_mem hx hx) (geomSeries_mem C e hx)
  exact ⟨⟨g, (mem_upperUnipotentGroup_iff C e).mpr
    ⟨hm, (unipotent_tensor_sub_one_mem_iff C e).mp hstrict⟩⟩, hrel⟩

/-- The polynomial giving the tensor part of the unipotent Cayley map. -/
def unipotentCayleyTensor (n : ℕ) (x : R) : R :=
  (1 + x) * geomSeries n x

/-- The inverse Cayley polynomial on upper unitriangular tensors. -/
def unipotentUncayleyTensor (n : ℕ) (g : R) : R :=
  ((2 : S)⁻¹ • geomSeries n ((2 : S)⁻¹ • (1 - g))) * (g - 1)

private theorem uncayley_properties (g : U) :
    let a : R := (g : G).1.1
    let x := unipotentUncayleyTensor n a
    x ∈ upperSkewTensor C e ∧ IsUnit (1 + a) ∧
      x * (1 + a) = a - 1 ∧ (1 + a) * x = a - 1 := by
  dsimp only
  let a : R := (g : G).1.1
  let y : R := (2 : S)⁻¹ • (1 - a)
  let b : R := (2 : S)⁻¹ • geomSeries n y
  let x : R := b * (a - 1)
  have ha : a - 1 ∈ F 1 := unipotent_tensor_sub_one_mem C e g
  have hy : y ∈ F 1 := (F 1).smul_mem _ (by rw [← neg_sub]; exact (F 1).neg_mem ha)
  have hsum : (1 + a) = (2 : S) • (1 - y) := by
    simp only [y, smul_sub, smul_smul, mul_inv_cancel₀ (two_ne_zero (α := S)), one_smul, two_smul]
    abel
  have hl : (1 + a) * b = 1 := by
    rw [hsum, show b = (2 : S)⁻¹ • geomSeries n y from rfl, mul_smul_comm, smul_mul_assoc,
      smul_smul, inv_mul_cancel₀ (two_ne_zero (α := S)), one_smul, mul_geomSeries C e hy]
  have hr : b * (1 + a) = 1 := by
    rw [hsum, show b = (2 : S)⁻¹ • geomSeries n y from rfl, smul_mul_assoc, mul_smul_comm,
      smul_smul, inv_mul_cancel₀ (two_ne_zero (α := S)), one_smul, geomSeries_mul C e hy]
  have hx1 : x * (1 + a) = a - 1 := by
    change b * (a - 1) * (1 + a) = a - 1
    rw [mul_assoc, show (a - 1) * (1 + a) = (1 + a) * (a - 1) by noncomm_ring,
      ← mul_assoc, hr, one_mul]
  have hx2 : (1 + a) * x = a - 1 := by
    change (1 + a) * (b * (a - 1)) = a - 1
    rw [← mul_assoc, hl, one_mul]
  have hunit : IsUnit (1 + a) := ⟨⟨1 + a, b, hl, hr⟩, rfl⟩
  have hm : (g : G).1.2 = 1 := ((mem_upperUnipotentGroup_iff C e).mp g.2).1
  have hgroup := ((ρ).mem_similitudes_iff_units _).mp (g : G).2
  rw [show ((g : G).1).2 = 1 from hm, map_one] at hgroup
  have hstar : ρ a * a = 1 := by
    have he := eq_inv_of_mul_eq_one_right hgroup
    change ((ρ).units (g : G).1.1 : R) * a = 1
    rw [he]
    exact Units.inv_mul _
  have he := congrArg (fun z : R => ρ z) hx2
  change ρ ((1 + a) * x) = ρ (a - 1) at he
  rw [AlgebraInvolution.apply_mul, show ρ (1 + a) = 1 + ρ a by
      rw [show ρ (1 + a) = ρ 1 + ρ a from (ρ).linear.map_add _ _, AlgebraInvolution.apply_one],
    involution_sub, AlgebraInvolution.apply_one] at he
  have hfinal := congrArg (· * a) he
  change (ρ x * (1 + ρ a)) * a = (ρ a - 1) * a at hfinal
  rw [mul_assoc, add_mul, one_mul, hstar, sub_mul, hstar, one_mul, add_comm a 1] at hfinal
  have hskew : ρ x = -x := by
    apply hunit.mul_left_injective
    change ρ x * (1 + a) = -x * (1 + a)
    rw [hfinal, neg_mul, hx1, neg_sub]
  have hxmem : x ∈ F 1 := by
    simpa only [zero_add] using
      mul_mem_upperTensorFiltration C e ((F 0).smul_mem _ (geomSeries_mem C e hy)) ha
  exact ⟨(mem_upperSkewTensor_iff C e).mpr ⟨hxmem, hskew⟩, hunit, hx1, hx2⟩

private def cayleyPoint (x : upperSkewTensor C e) : U :=
  (exists_unipotent_cayley C e x).choose

private theorem cayleyPoint_relation (x : upperSkewTensor C e) :
    ((cayleyPoint C e x : U) : G).1.1.val * (1 - (x : R)) = 1 + (x : R) :=
  (exists_unipotent_cayley C e x).choose_spec

private def uncayleyPoint (g : U) : upperSkewTensor C e :=
  ⟨unipotentUncayleyTensor n ((g : G).1.1 : R), (uncayley_properties C e g).1⟩

/-- Global Cayley coordinates on the upper unipotent subgroup. -/
def upperUnipotentCayley (hn : 0 < n) : upperSkewTensor C e ≃ U where
  toFun := cayleyPoint C e
  invFun := uncayleyPoint C e
  left_inv x := by
    have hrel := cayleyPoint_relation C e x
    let g : U := cayleyPoint C e x
    let a : R := (g : G).1.1
    change a * (1 - (x : R)) = 1 + (x : R) at hrel
    have hx : (1 + a) * (x : R) = a - 1 := by
      rw [mul_sub, mul_one] at hrel
      rw [add_mul, one_mul]
      calc
        (x : R) + a * (x : R) = a - (a - a * (x : R)) + (x : R) := by abel
        _ = a - 1 := by rw [hrel]; abel
    obtain ⟨-, hu, -, hx'⟩ := uncayley_properties C e g
    apply Subtype.ext
    exact hu.mul_right_injective (hx'.trans hx.symm)
  right_inv g := by
    let x := uncayleyPoint C e g
    let a : R := (g : G).1.1
    let b : R := ((cayleyPoint C e x : U) : G).1.1
    have hrel := cayleyPoint_relation C e x
    change b * (1 - (x : R)) = 1 + (x : R) at hrel
    have hx := (uncayley_properties C e g).2.2.2
    change (1 + a) * (x : R) = a - 1 at hx
    have hg : a * (1 - (x : R)) = 1 + (x : R) := by
      rw [add_mul, one_mul] at hx
      rw [mul_sub, mul_one]
      calc
        a - a * (x : R) = a - ((x : R) + a * (x : R)) + (x : R) := by abel
        _ = 1 + (x : R) := by rw [hx]; abel
    have he := congrArg (· * geomSeries n (x : R)) (hrel.trans hg.symm)
    simp only [mul_assoc,
      mul_geomSeries C e ((mem_upperSkewTensor_iff C e).mp x.2).1, mul_one] at he
    apply Subtype.ext
    apply pointMatrices_injective C e hn
    exact congrArg (C.coordinatesOver e) he

theorem upperUnipotentCayley_relation (hn : 0 < n) (x : upperSkewTensor C e) :
    (((upperUnipotentCayley C e hn x : U) : G).1.1 : R) * (1 - (x : R)) =
      1 + (x : R) :=
  cayleyPoint_relation C e x

theorem upperUnipotentCayley_tensor (hn : 0 < n) (x : upperSkewTensor C e) :
    (((upperUnipotentCayley C e hn x : U) : G).1.1 : R) = unipotentCayleyTensor n (x : R) := by
  rw [unipotentCayleyTensor, ← upperUnipotentCayley_relation C e hn x, mul_assoc,
    mul_geomSeries C e ((mem_upperSkewTensor_iff C e).mp x.2).1, mul_one]

theorem upperUnipotentCayley_symm_tensor (hn : 0 < n) (g : U) :
    ((upperUnipotentCayley C e hn).symm g : R) = unipotentUncayleyTensor n ((g : G).1.1 : R) :=
  rfl

end Langlands.Shimura.KottwitzLocal
