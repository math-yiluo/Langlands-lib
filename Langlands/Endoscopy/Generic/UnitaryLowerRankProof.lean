import Langlands.Endoscopy.Generic.UnitaryLowerRank
import Langlands.Endoscopy.Generic.MatrixLowerRankProof
import Langlands.Endoscopy.Tempered.LieDimensionProof

/-! # Rational unitary commutators and scalar extension -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Module UnitaryRegular Tempered.TraceCartan Shimura.KottwitzDual
open scoped _root_.Matrix
namespace UnitaryLowerRank
variable {F : Type} [Field F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ)

abbrev Mat := Matrix (Fin n) (Fin n) (Extension a)
abbrev J := signedAntidiagonal n (Extension a)

def sigma : Mat a n →ₗ[F] Mat a n where
  toFun X := Xᴴ
  map_add' := Matrix.conjTranspose_add
  map_smul' c X := by
    have h : star (algebraMap F (Extension a) c) = algebraMap F (Extension a) c :=
      (conjugation a).commutes c
    change (c • X)ᴴ = c • Xᴴ
    rw [← IsScalarTower.algebraMap_smul (Extension a) c X, Matrix.conjTranspose_smul, h,
      IsScalarTower.algebraMap_smul]

def trace : Mat a n →ₗ[F] F :=
  (QuadraticAlgebra.reₗ (a : F) 0).comp (Matrix.traceLinearMap (Fin n) F (Extension a))

theorem trace_separates (x : Mat a n) (h : ∀ y, trace a n (x * y) = 0) : x = 0 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro y
  rw [zero_mul, Matrix.trace_zero]
  by_contra hy
  have hc := h ((Matrix.trace (x * y))⁻¹ • y)
  change (Matrix.trace (x * _)).re = 0 at hc
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hy] at hc
  exact one_ne_zero (α := F) hc

theorem gram_unit : IsUnit (J a n) := (signedAntidiagonalUnit n (Extension a)).isUnit

theorem gram_sign : sigma a n (J a n) = J a n ∨ sigma a n (J a n) = -J a n := by
  have he : sigma a n (J a n) = (J a n)ᵀ := by
    change (J a n)ᴴ = _
    ext i j : 1
    simp [J, signedAntidiagonal, apply_ite star]
  rw [he, ← (gram_unit a n).mul_right_inj, ← (gram_unit a n).mul_right_inj (b := (J a n)ᵀ)]
  unfold J
  rw [signedAntidiagonal_mul_transpose, mul_neg, signedAntidiagonal_mul_self]
  rcases neg_one_pow_eq_or (Extension a) (n-1) with e|e <;> simp [e]

variable [CharZero F]

theorem triple (x : lieSpace a n) (hx : IsNilpotent x.val) :
    ∃ h f : Mat a n, h ∈ lieSpace a n ∧ f ∈ lieSpace a n ∧ IsNilpotent f ∧
      x.val * f - f * x.val = h ∧ h * x.val - x.val * h = (2 : F) • x.val ∧
        h * f - f * h = -((2 : F) • f) := by
  apply skewTriple (J a n) (sigma a n) (trace a n) (gram_unit a n) Matrix.conjTranspose_mul
    Matrix.conjTranspose_conjTranspose (gram_sign a n) _ _ (trace_separates a n) x.val hx x.property
  · intro u v
    change (Matrix.trace (u * v)).re = (Matrix.trace (v * u)).re
    rw [Matrix.trace_mul_comm]
  · intro u hu
    change (Matrix.trace u).re = 0
    rw [(Matrix.isNilpotent_trace_of_isNilpotent hu).eq_zero]
    rfl

omit [CharZero F] in
private theorem closed (x y : lieSpace a n) : x.val * y.val - y.val * x.val ∈ lieSpace a n := by
  have hx : x.valᴴ * J a n = -(J a n * x.val) := eq_neg_of_add_eq_zero_left x.property
  have hy : y.valᴴ * J a n = -(J a n * y.val) := eq_neg_of_add_eq_zero_left y.property
  change (x.val * y.val - y.val * x.val)ᴴ * J a n + J a n * (x.val * y.val - y.val * x.val) = 0
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    sub_mul, mul_assoc, mul_assoc, hx, hy, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
    hy, hx, neg_mul, neg_mul, neg_neg, neg_neg, mul_assoc, mul_assoc, mul_sub]
  abel

private def combine (S : Submodule F (Mat a n)) : S × S →ₗ[F] Mat a n where
  toFun p := p.1.val + (⟨0,1⟩ : Extension a) • p.2.val
  map_add' p q := by simp [smul_add, add_add_add_comm]
  map_smul' c p := by simp [smul_add, smul_comm c]

private theorem inj (S : Submodule F (Mat a n)) (hs : S ≤ lieSpace a n) :
    Function.Injective (combine a n S) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨u,v⟩ h
  let τ : Extension a := ⟨0,1⟩
  have hτ : τ ≠ 0 := fun hz => one_ne_zero (congrArg QuadraticAlgebra.im hz : (1 : F) = 0)
  have ht : star τ = -τ := by ext <;> simp [τ]
  change u.val + τ • v.val = 0 at h
  have hu : u.valᴴ * J a n = -(J a n * u.val) := eq_neg_of_add_eq_zero_left (hs u.property)
  have hv : v.valᴴ * J a n = -(J a n * v.val) := eq_neg_of_add_eq_zero_left (hs v.property)
  rw [eq_neg_of_add_eq_zero_left h, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, ht,
    neg_smul, neg_neg, Matrix.smul_mul, hv, mul_neg, Matrix.mul_smul, neg_neg, smul_neg] at hu
  have hz : (2 : Extension a) • (τ • (J a n * v.val)) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hu.symm
  rw [smul_eq_zero, smul_eq_zero] at hz
  have h0 : v.val = 0 := (gram_unit a n).mul_right_inj.mp
    (((hz.resolve_left two_ne_zero).resolve_left hτ).trans (mul_zero _).symm)
  rw [h0,smul_zero,add_zero] at h
  exact Prod.mk_eq_zero.mpr ⟨Subtype.ext h,Subtype.ext h0⟩

theorem dimension : finrank F (lieSpace a n) = n * n := by
  have hi := LinearMap.finrank_le_finrank_of_injective (inj a n (lieSpace a n) le_rfl)
  unfold Mat at hi
  rw [finrank_prod, finrank_matrix, Fintype.card_fin, QuadraticAlgebra.finrank_eq_two] at hi
  have hl := (Tempered.lieDimension F).2.2.2 a n
  omega

theorem rank_le (x : lieSpace a n) :
    finrank F (LinearMap.range
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace a n).subtype)) ≤
    finrank (Extension a) (LinearMap.range
      (LinearMap.mulLeft (Extension a) x.val - LinearMap.mulRight (Extension a) x.val)) := by
  let S := LinearMap.range
    ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace a n).subtype)
  let D := LinearMap.mulLeft (Extension a) x.val - LinearMap.mulRight (Extension a) x.val
  let R := LinearMap.range D
  have hs : S ≤ lieSpace a n := by
    rintro _ ⟨y,rfl⟩
    exact closed a n x y
  have hr (u : S) : u.val ∈ R := by
    obtain ⟨y,hy⟩ := u.property
    exact ⟨y.val,hy⟩
  have hm (p : S × S) : combine a n S p ∈ R.restrictScalars F :=
    R.add_mem (hr p.1) (R.smul_mem (⟨0,1⟩ : Extension a) (hr p.2))
  have hi : Function.Injective ((combine a n S).codRestrict (R.restrictScalars F) hm) :=
    fun _ _ h => inj a n S hs (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod] at hle
  change finrank F S + finrank F S ≤ finrank F R at hle
  rw [← Module.finrank_mul_finrank F (Extension a) R, QuadraticAlgebra.finrank_eq_two] at hle
  change finrank F S ≤ finrank (Extension a) R
  omega

end UnitaryLowerRank

theorem unitaryLowerRank : UnitaryLowerRankStatement := by
  intro F _ _ a _ n x hn hx
  obtain ⟨h,f,_,_,_,hxf,hhx,hhf⟩ := UnitaryLowerRank.triple a n x ⟨_,hx⟩
  have hhx' : h * x.val - x.val * h = (2 : Extension a) • x.val := by
    rw [hhx, ← IsScalarTower.algebraMap_smul (Extension a), map_ofNat]
  have hhf' : h * f - f * h = -((2 : Extension a) • f) := by
    rw [hhf, ← IsScalarTower.algebraMap_smul (Extension a), map_ofNat]
  refine lt_of_le_of_lt (UnitaryLowerRank.rank_le a n x) ?_
  simpa only [Fintype.card_fin] using matrixLowerRank x.val h f (n-1)
    (by rw [Fintype.card_fin]; omega) hx hxf hhx' hhf'

end Langlands.Endoscopy.Generic
