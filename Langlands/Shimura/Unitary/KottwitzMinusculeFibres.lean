import Langlands.Shimura.Unitary.KottwitzMinusculeSupport
import Langlands.Representation.Unramified.MinusculeCosets
import Mathlib.Algebra.Ring.GeomSum

/-! # The unipotent fibres of the minuscule similitude double coset -/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open NumberField
open scoped Classical TensorProduct Matrix

universe u v w uU uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual
open Langlands.Unramified.MinusculeCosets (IsRadicalPair)

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

section UpperUnitriangular

variable {S : Type uS} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

private theorem matrix_mul_diag_entry {F : Type*} [Field F] {M N : Matrix (Fin n) (Fin n) F}
    (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) (k : Fin n) :
    (M * N) k k = M k k * N k k := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single k]
  intro j hj
  rcases lt_or_gt_of_ne hj with h | h
  · rw [hM h, zero_mul]
  · rw [hN h, mul_zero]

private theorem strictlyUpper_pow_eq_zero {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} (hM : ∀ i j, j ≤ i → M i j = 0) : M ^ n = 0 := by
  have hpow (d : ℕ) (i j : Fin n) (h : (M ^ d) i j ≠ 0) : i.val + d ≤ j.val := by
    induction d generalizing i j with
    | zero =>
      have he : i = j := by by_contra hn; exact h (by simp [Matrix.one_apply_ne hn])
      simp [he]
    | succ d ih =>
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have he : k < j := lt_of_not_ge (fun h => right_ne_zero_of_mul hk (hM k j h))
      have hd := ih i k (left_ne_zero_of_mul hk)
      have hkj := Fin.lt_def.mp he
      omega
  ext i j
  change (M ^ n) i j = 0
  by_contra h
  have := hpow n i j h
  have := j.isLt
  omega

private def Unitriangular (x : S ⊗[ℚ] A) : Prop :=
  ∀ i, (C.coordinatesOver e x i).IsUpperTriangular ∧ ∀ k, C.coordinatesOver e x i k k = 1

private def unitriangularUnit (x : S ⊗[ℚ] A) (hx : Unitriangular C e x) : (S ⊗[ℚ] A)ˣ := by
  let y := ∑ d ∈ Finset.range n, (1 - x) ^ d
  have hnil : (1 - x) ^ n = 0 := C.coordinatesOver_injective e (by
    rw [map_pow, map_sub, map_one, map_zero]
    funext i
    change (1 - C.coordinatesOver e x i) ^ n = 0
    apply strictlyUpper_pow_eq_zero
    intro k l hkl
    rcases eq_or_lt_of_le hkl with h | h
    · subst l
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, (hx i).2, sub_self]
    · simp [Matrix.one_apply_ne h.ne', (hx i).1 h])
  exact ⟨x, y, by simpa [y, hnil] using (mul_neg_geom_sum (1 - x) n),
    by simpa [y, hnil] using (geom_sum_mul_neg (1 - x) n)⟩

private theorem unitriangularUnit_inv_integral {x : S ⊗[ℚ] A} (hx : Unitriangular C e x)
    (hint : x ∈ matrixOrder C e) : ((unitriangularUnit C e x hx)⁻¹ : (S ⊗[ℚ] A)ˣ).val ∈ matrixOrder C e := by
  change ∑ d ∈ Finset.range n, (1 - x) ^ d ∈ matrixOrder C e
  exact sum_mem fun d _ => pow_mem (sub_mem (one_mem _) hint) d

private theorem unitriangular_inv {x : (S ⊗[ℚ] A)ˣ} (hx : Unitriangular C e x.val) :
    Unitriangular C e (x⁻¹ : (S ⊗[ℚ] A)ˣ).val := by
  intro i
  let U := Units.map ((Pi.evalRingHom _ i).comp (C.coordinatesOver e)).toMonoidHom x
  have hu : U ∈ GeneralLinear.upperUnipotent n (PadicAlgCl p) := hx i
  change U⁻¹ ∈ GeneralLinear.upperUnipotent n (PadicAlgCl p)
  exact inv_mem hu

private theorem inv_mem_matrixOrder_of_unitriangular {x : (S ⊗[ℚ] A)ˣ}
    (hx : Unitriangular C e x.val) (hint : x.val ∈ matrixOrder C e) :
    (x⁻¹ : (S ⊗[ℚ] A)ˣ).val ∈ matrixOrder C e := by
  have he : x = unitriangularUnit C e x.val hx := Units.ext rfl
  rw [he]
  exact unitriangularUnit_inv_integral C e hx hint

end UpperUnitriangular

section Radical

variable {S : Type uS} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)
variable (a : Cocharacter E n)

local notation "R" => S ⊗[ℚ] A
local notation "starS" => σ.rationalInvolution.baseChange S

/-- The linear space of skew matrices on the upper radical positions of the
cocharacter. Products of any two elements of this space vanish. -/
def skewRadical : Submodule S R where
  carrier := {x | (∀ i k l, ¬IsRadicalPair (exponentPositions hΦ a i) k l →
    C.coordinatesOver e x i k l = 0) ∧ starS x = -x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    refine ⟨fun i k l h => ?_, by rw [AlgebraInvolution.apply_add, hx.2, hy.2, neg_add]⟩
    simp only [map_add, Pi.add_apply, Matrix.add_apply, hx.1 i k l h, hy.1 i k l h, add_zero]
  smul_mem' b x hx := by
    refine ⟨fun i k l h => ?_, by rw [AlgebraInvolution.apply_smul, hx.2, smul_neg]⟩
    simp only [C.coordinatesOver_smul, Pi.smul_apply, Matrix.smul_apply, hx.1 i k l h, smul_zero]

theorem mem_skewRadical_iff (x : R) : x ∈ skewRadical hΦ C e a ↔
    (∀ i k l, ¬IsRadicalPair (exponentPositions hΦ a i) k l → C.coordinatesOver e x i k l = 0) ∧
      starS x = -x := Iff.rfl

private theorem skewRadical_mul_zero (x y : skewRadical hΦ C e a) : (x : R) * y = 0 := by
  apply C.coordinatesOver_injective e
  funext i
  ext k l
  rw [map_mul, Pi.mul_apply, Matrix.mul_apply, map_zero, Pi.zero_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hx : IsRadicalPair (exponentPositions hΦ a i) k j
  · rw [y.2.1 i j l (fun hy => hx.2.1 hy.1), mul_zero]
  · rw [x.2.1 i k j hx, zero_mul]

/-- The unipotent point with the indicated skew radical entries. -/
def radicalPoint (x : skewRadical hΦ C e a) : σ.rationalInvolution.Points S :=
  let hx := skewRadical_mul_zero hΦ C e a x x
  let X : R := x
  have hstar : starS (1 + X) = 1 - X := by
    rw [AlgebraInvolution.apply_add, AlgebraInvolution.apply_one, x.2.2, sub_eq_add_neg]
  have hmul : (1 + X) * (1 - X) = 1 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hx, sub_zero, sub_add_cancel]
  have hmul' : (1 - X) * (1 + X) = 1 := by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hx, add_zero, add_sub_cancel_right]
  ⟨(⟨1 + X, 1 - X, hmul, hmul'⟩, 1), by
    rw [(σ.rationalInvolution.baseChange S).mem_similitudes_iff]
    change (1 + X) * starS (1 + X) = algebraMap S R (1 : S)
    rw [hstar, hmul, map_one]⟩

@[simp] theorem radicalPoint_val (x : skewRadical hΦ C e a) :
    (pointTensorUnit (radicalPoint hΦ C e a x)).val = 1 + (x : R) := rfl

@[simp] theorem radicalPoint_inv_val (x : skewRadical hΦ C e a) :
    (pointTensorUnit (radicalPoint hΦ C e a x)⁻¹).val = 1 - (x : R) := rfl

theorem radicalPoint_mem_level_iff (x : skewRadical hΦ C e a) :
    radicalPoint hΦ C e a x ∈ integralLevel C e ↔ (x : R) ∈ matrixOrder C e := by
  change (1 + (x : R)) ∈ matrixOrder C e ∧ (1 - (x : R)) ∈ matrixOrder C e ↔ _
  constructor
  · rintro ⟨hx, -⟩
    have he := sub_mem hx (one_mem (matrixOrder C e))
    rwa [add_sub_cancel_left] at he
  · intro hx
    exact ⟨add_mem (one_mem _) hx, sub_mem (one_mem _) hx⟩

private theorem radicalPoint_upper (x : skewRadical hΦ C e a) :
    IsUpperUnipotent C e (radicalPoint hΦ C e a x) := by
  refine ⟨rfl, fun i k => ?_, fun i k l h => ?_⟩
  · change C.coordinatesOver e (1 + (x : R)) i k k = 1
    simp only [map_add, map_one, Pi.add_apply, Pi.one_apply, Matrix.add_apply,
      Matrix.one_apply_eq, x.2.1 i k k (fun h => lt_irrefl _ h.2.2), add_zero]
  · change C.coordinatesOver e (1 + (x : R)) i k l = 0
    simp only [map_add, map_one, Pi.add_apply, Pi.one_apply, Matrix.add_apply,
      Matrix.one_apply_ne h.ne', x.2.1 i k l (fun h' => h.not_gt h'.2.2), add_zero]

private theorem radicalPoint_inv_mul (x y : skewRadical hΦ C e a) :
    (radicalPoint hΦ C e a x)⁻¹ * radicalPoint hΦ C e a y = radicalPoint hΦ C e a (y - x) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (1 - (x : R)) * (1 + (y : R)) = 1 + ((y - x : skewRadical hΦ C e a) : R)
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      skewRadical_mul_zero hΦ C e a x y, add_zero, Submodule.coe_sub]
    abel
  · show ((1 : Sˣ)⁻¹ * 1 : Sˣ) = 1
    simp

end Radical

section Conjugation

variable {S : Type uS} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)
variable {a : Cocharacter E n} {nfun : (K →+* ℂ) → ℕ}
variable {t : σ.rationalInvolution.Points S}
variable (ht : IsCocharacterPoint hΦ C e a t) (ha : IsMinusculeExponent hΦ nfun a)

private theorem radicalPoint_neg (x : skewRadical hΦ C e a) :
    (radicalPoint hΦ C e a x)⁻¹ = radicalPoint hΦ C e a (-x) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change 1 - (x : S ⊗[ℚ] A) = 1 + ((-x : skewRadical hΦ C e a) : S ⊗[ℚ] A)
    exact sub_eq_add_neg _ _
  · show ((1 : Sˣ)⁻¹ : Sˣ) = 1
    exact inv_one

include ht ha in
private theorem radicalPoint_conjugate (hn : 0 < n) (x : skewRadical hΦ C e a) :
    t⁻¹ * radicalPoint hΦ C e a x * t = radicalPoint hΦ C e a ((p : S)⁻¹ • x) := by
  apply pointMatrices_injective C e hn
  funext i
  ext k l
  have hscalar : e ((p : S)⁻¹) = (p : PadicAlgCl p)⁻¹ := by rw [map_inv₀, map_natCast]
  simp only [pointMatrices_mul, cocharacterPoint_coordinates hΦ C e ht,
    cocharacterPoint_inverse hΦ C e ht]
  change ((Matrix.diagonal (fun k => (p : PadicAlgCl p) ^ (-labelledExponent hΦ a i k)) *
      C.coordinatesOver e (1 + (x : S ⊗[ℚ] A)) i) *
      Matrix.diagonal (fun k => (p : PadicAlgCl p) ^ labelledExponent hΦ a i k)) k l =
    C.coordinatesOver e (1 + (p : S)⁻¹ • (x : S ⊗[ℚ] A)) i k l
  simp only [map_add, map_one, Pi.add_apply, Pi.one_apply, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, C.coordinatesOver_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, hscalar]
  have hp : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases hx : IsRadicalPair (exponentPositions hΦ a i) k l
  · have hk := (mem_exponentPositions hΦ a i k).mp hx.1
    have hl : labelledExponent hΦ a i l = 0 := by
      rcases ha.2.1 i l with h | h
      · exact h
      · exact (hx.2.1 ((mem_exponentPositions hΦ a i l).mpr h)).elim
    simp [hk, hl, Matrix.one_apply_ne hx.2.2.ne]
  · rw [x.2.1 i k l hx, mul_zero, add_zero]
    by_cases hkl : k = l
    · subst l
      simp [zpow_neg, zpow_ne_zero _ hp]
    · simp [Matrix.one_apply_ne hkl]

private theorem upperUnipotent_mul {g h : σ.rationalInvolution.Points S}
    (hg : IsUpperUnipotent C e g) (hh : IsUpperUnipotent C e h) :
    IsUpperUnipotent C e (g * h) := by
  have hm (i : K →+* ℂ) : pointMatrixUnit C e i (g * h) ∈ GeneralLinear.upperUnipotent n (PadicAlgCl p) := by
    rw [map_mul]
    exact mul_mem ⟨(fun _ _ hkl => hg.2.2 i _ _ hkl), hg.2.1 i⟩
      ⟨(fun _ _ hkl => hh.2.2 i _ _ hkl), hh.2.1 i⟩
  exact ⟨by rw [map_mul, hg.1, hh.1, mul_one], fun i => (hm i).2,
    fun i k l hk => (hm i).1 hk⟩

end Conjugation

section GraphExtraction

variable {S : Type uS} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)
variable {a : Cocharacter E n} {nfun : (K →+* ℂ) → ℕ}

local notation "R" => S ⊗[ℚ] A
local notation "starS" => σ.rationalInvolution.baseChange S
local notation "coords" => C.coordinatesOver e
local notation "J" => integralLevel C e
local notation "G" => σ.rationalInvolution.Points S
local notation "O" => matrixOrder C e

private theorem strictlyUpper_mul_upper {F : Type*} [Field F] {M N : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i j, j ≤ i → M i j = 0) (hN : N.IsUpperTriangular) :
    ∀ i j, j ≤ i → (M * N) i j = 0 := by
  intro i j hji
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ≤ i
  · rw [hM i k hk, zero_mul]
  · rw [hN (hji.trans_lt (lt_of_not_ge hk)), mul_zero]

private theorem skew_of_isotropic_graph {P Q X g d : R}
    (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hP : P * X = X) (hQ : X * Q = X) (hstarQ : starS Q = P) (hstarP : starS P = Q)
    (hd : IsUnit d) (hg : g * Q = (Q + X) * d) (hiso : starS (g * Q) * (g * Q) = 0) :
    starS X = -X := by
  have hσP : P * starS X = starS X := by
    simpa only [AlgebraInvolution.apply_mul, hstarQ] using congrArg starS hQ
  have hσQ : starS X * Q = starS X := by
    simpa only [AlgebraInvolution.apply_mul, hstarP] using congrArg starS hP
  have hσX : starS X * X = 0 := by
    calc
      starS X * X = (starS X * Q) * (P * X) := by rw [hσQ, hP]
      _ = starS X * (Q * P) * X := by simp only [mul_assoc]
      _ = 0 := by rw [hQP, mul_zero, zero_mul]
  have he : (P + starS X) * (Q + X) = starS X + X := by
    rw [add_mul, mul_add, mul_add, hPQ, hP, hσQ, hσX, zero_add, add_zero, add_comm]
  rw [hg, AlgebraInvolution.apply_mul, AlgebraInvolution.apply_add, hstarQ,
    ← mul_assoc (starS d * (P + starS X)), mul_assoc (starS d), he] at hiso
  obtain ⟨du, rfl⟩ := hd
  have hcancel : ((σ.rationalInvolution.baseChange S).units du : R) * (starS X + X) * (du : R) = 0 := hiso
  have hsum : starS X + X = 0 := by
    apply (((σ.rationalInvolution.baseChange S).units du).mulLeft).injective
    apply du.mulRight.injective
    change ((σ.rationalInvolution.baseChange S).units du : R) * (starS X + X) * (du : R) = ((σ.rationalInvolution.baseChange S).units du : R) * 0 * (du : R)
    simpa only [mul_zero, zero_mul] using hcancel
  exact eq_neg_of_add_eq_zero_left hsum

/-- The integral upper-triangular representative is the graph of its
valuation-zero columns. The Schur complement and its inverse are integral
in the residual upper-unipotent factor. -/
private theorem exists_integral_radical_factor (hn : 0 < n)
    {t u : G} (ht : IsCocharacterPoint hΦ C e a t) (ha : IsMinusculeExponent hΦ nfun a)
    (hu : IsUpperUnipotent C e u) (hg : (pointTensorUnit (t * u)).val ∈ O)
    (hgi : (p : S) • (pointTensorUnit (t * u)⁻¹).val ∈ O) :
    ∃ x : skewRadical hΦ C e a, (x : R) ∈ O ∧
      ∃ v : G, v ∈ J ∧ t * u = radicalPoint hΦ C e a x * t * v := by
  let : CharZero S := Algebra.charZero_of_charZero ℚ S
  let U := exponentPositions hΦ a
  let I₁ (i : K →+* ℂ) (k : Fin n) : PadicAlgCl p := if k ∈ U i then 1 else 0
  let I₀ (i : K →+* ℂ) (k : Fin n) : PadicAlgCl p := if k ∈ U i then 0 else 1
  let g : G := t * u
  let T := pointTensorUnit t
  let G₀ := pointTensorUnit g
  let P : R := ((p : S) - 1)⁻¹ • ((T : R) - 1)
  let Q : R := 1 - P
  have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp1 : (p : PadicAlgCl p) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)
  have hb (i : K →+* ℂ) (k : Fin n) (h : k ∉ U i) : labelledExponent hΦ a i k = 0 := by
    rcases ha.2.1 i k with hz | ho
    · exact hz
    · exact (h ((mem_exponentPositions hΦ a i k).mpr ho)).elim
  have hTc (i : K →+* ℂ) : coords (T : R) i =
      Matrix.diagonal fun k => (p : PadicAlgCl p) ^ labelledExponent hΦ a i k :=
    cocharacterPoint_coordinates hΦ C e ht i
  have hP (i : K →+* ℂ) : coords P i = Matrix.diagonal (I₁ i) := by
    dsimp only [P]
    rw [C.coordinatesOver_smul, map_inv₀, map_sub, map_natCast, map_one, map_sub, map_one,
      Pi.smul_apply, Pi.sub_apply, Pi.one_apply, hTc]
    ext k l
    by_cases hkl : k = l
    · subst l
      by_cases hk : k ∈ U i
      · have hk' := (mem_exponentPositions hΦ a i k).mp hk
        simp [I₁, hk, hk', inv_mul_cancel₀ hp1]
      · simp [I₁, hk, hb i k hk]
    · simp [Matrix.diagonal_apply_ne _ hkl, Matrix.one_apply_ne hkl]
  have hQ (i : K →+* ℂ) : coords Q i = Matrix.diagonal (I₀ i) := by
    simp only [Q, map_sub, map_one, Pi.sub_apply, Pi.one_apply, hP]
    ext k l
    by_cases hkl : k = l
    · subst l
      by_cases hk : k ∈ U i <;> simp [I₁, I₀, hk]
    · simp [Matrix.diagonal_apply_ne _ hkl, Matrix.one_apply_ne hkl]
  have hpp : P * P = P := C.coordinatesOver_injective e (by
    funext i
    rw [map_mul, Pi.mul_apply, hP, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases hk : k ∈ U i <;> simp [I₁, hk])
  have hpq : P * Q = 0 := by
    show P * (1 - P) = 0
    rw [mul_sub, mul_one, hpp, sub_self]
  have hqp : Q * P = 0 := by
    show (1 - P) * P = 0
    rw [sub_mul, one_mul, hpp, sub_self]
  have hqq : Q * Q = Q := by rw [show Q * Q = Q * (1 - P) from rfl, mul_sub, mul_one, hqp, sub_zero]
  have hpqsum : P + Q = 1 := by
    show P + (1 - P) = 1
    abel
  have hstarP : starS P = Q := C.coordinatesOver_injective e (by
    funext i
    ext k l
    rw [C.coordinatesOver_involution e hn, hP, hQ, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst l
      by_cases hk : k ∈ U i
      · have hnot : k.rev ∉ U (ComplexEmbedding.conjugate i) := fun h =>
          ((exponentPositions_conj hΦ ha i k.rev).mp h) (by rw [Fin.rev_rev]; exact hk)
        simp [I₁, I₀, hnot, hk]
      · have hmem : k.rev ∈ U (ComplexEmbedding.conjugate i) :=
          (exponentPositions_conj hΦ ha i k.rev).mpr (by rw [Fin.rev_rev]; exact hk)
        simp [I₁, I₀, hmem, hk]
    · have hrev : l.rev ≠ k.rev := fun h => hkl (Fin.rev_injective h.symm)
      simp [hrev, hkl])
  have hstarQ : starS Q = P := by rw [← hstarP, AlgebraInvolution.apply_apply]
  have hIntDiag (I : (K →+* ℂ) → Fin n → PadicAlgCl p) (h : ∀ i k, I i k = 0 ∨ I i k = 1)
      {x : R} (hx : ∀ i, coords x i = Matrix.diagonal (I i)) : x ∈ O := by
    rw [mem_matrixOrder_iff]
    intro i k l
    rw [hx, Matrix.diagonal_apply]
    split_ifs
    · rcases h i k with h' | h' <;> simp [h', one_mem, zero_mem]
    · exact zero_mem _
  have hPO : P ∈ O := hIntDiag I₁ (fun i k => by dsimp only [I₁]; split_ifs <;> simp) hP
  have hQO : Q ∈ O := sub_mem (one_mem _) hPO
  have hT : (T : R) = (p : S) • P + Q := C.coordinatesOver_injective e (by
    funext i
    rw [hTc, map_add,
      C.coordinatesOver_smul, map_natCast, Pi.add_apply, Pi.smul_apply, hP, hQ,
      ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 1
    funext k
    by_cases hk : k ∈ U i
    · simp [I₁, I₀, hk, (mem_exponentPositions hΦ a i k).mp hk]
    · simp [I₁, I₀, hk, hb i k hk])
  have hQ_T : Q * (T : R) = Q := by rw [hT, mul_add, mul_smul_comm, hqp, smul_zero, zero_add, hqq]
  have hT_Q : (T : R) * Q = Q := by rw [hT, add_mul, smul_mul_assoc, hpq, smul_zero, zero_add, hqq]
  have hT_P : (T : R) * P = (p : S) • P := by rw [hT, add_mul, smul_mul_assoc, hpp, hqp, add_zero]
  have hQ_Tinv : Q * (T⁻¹ : Rˣ).val = Q := by
    have he := congrArg (fun x : R => x * (T⁻¹ : Rˣ).val) hQ_T
    simpa only [mul_assoc, Units.mul_inv, mul_one] using he.symm
  have hTinv_Q : (T⁻¹ : Rˣ).val * Q = Q := by
    have he := congrArg (fun x : R => (T⁻¹ : Rˣ).val * x) hT_Q
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using he.symm
  have hG_upper (i : K →+* ℂ) : (coords G₀.val i).IsUpperTriangular := by
    change (pointMatrices C e (t * u) i).IsUpperTriangular
    rw [pointMatrices_mul, cocharacterPoint_coordinates hΦ C e ht]
    exact (Matrix.blockTriangular_diagonal _).mul (fun _ _ hkl => hu.2.2 i _ _ hkl)
  have hG_diag_zero (i : K →+* ℂ) (k : Fin n) (hk : k ∉ U i) : coords G₀.val i k k = 1 := by
    change pointMatrices C e (t * u) i k k = 1
    rw [pointMatrices_mul, cocharacterPoint_coordinates hΦ C e ht,
      Matrix.diagonal_mul, hu.2.1, hb i k hk, zpow_zero, one_mul]
  let D₀ : R := P + Q * G₀.val * Q
  have hD₀ : Unitriangular C e D₀ := by
    intro i
    simp only [D₀]
    rw [map_add, Pi.add_apply, map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, hP, hQ]
    refine ⟨(Matrix.blockTriangular_diagonal _).add
      (((Matrix.blockTriangular_diagonal _).mul (hG_upper i)).mul (Matrix.blockTriangular_diagonal _)), ?_⟩
    intro k
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
    by_cases hk : k ∈ U i
    · simp [I₁, I₀, hk]
    · simp [I₁, I₀, hk, hG_diag_zero i k hk]
  let d := unitriangularUnit C e D₀ hD₀
  let di : R := (d⁻¹ : Rˣ).val
  have hdO : D₀ ∈ O := add_mem hPO (mul_mem (mul_mem hQO hg) hQO)
  have hdiO : di ∈ O := unitriangularUnit_inv_integral C e hD₀ hdO
  have hQd : Q * d.val = Q * G₀.val * Q := by
    change Q * (P + Q * G₀.val * Q) = _
    rw [mul_add, hqp, ← mul_assoc Q (Q * G₀.val) Q, ← mul_assoc Q Q G₀.val, hqq, zero_add]
  have hdQ : d.val * Q = Q * G₀.val * Q := by
    change (P + Q * G₀.val * Q) * Q = _
    rw [add_mul, hpq, mul_assoc (Q * G₀.val) Q Q, hqq, zero_add]
  have hQdi : Q * di = di * Q := (show Commute Q (d : R) from hQd.trans hdQ.symm).units_inv_right.eq
  let X : R := P * G₀.val * Q * di
  have hXd : X * d.val = P * G₀.val * Q := by
    change P * G₀.val * Q * di * d.val = _
    rw [mul_assoc (P * G₀.val * Q) di d.val, Units.inv_mul, mul_one]
  have hPX : P * X = X := by
    simp only [X, ← mul_assoc, hpp]
  have hXQ : X * Q = X := by
    change P * G₀.val * Q * di * Q = P * G₀.val * Q * di
    rw [mul_assoc (P * G₀.val * Q) di Q, ← hQdi,
      ← mul_assoc (P * G₀.val * Q) Q di, mul_assoc (P * G₀.val) Q Q, hqq]
  have hQX : Q * X = 0 := by simp only [X, ← mul_assoc, hqp, zero_mul]
  have hXP : X * P = 0 := by rw [← hXQ, mul_assoc, hqp, mul_zero]
  have hX2 : X * X = 0 := by
    calc
      X * X = X * (P * X) := congrArg (X * ·) hPX.symm
      _ = 0 := by rw [← mul_assoc, hXP, zero_mul]
  have hGQ : G₀.val * Q = (Q + X) * d.val := by
    rw [add_mul, hQd, hXd, ← add_mul, ← add_mul, add_comm Q P, hpqsum, one_mul]
  have hmult : AlgebraInvolution.Points.multiplier σ.rationalInvolution S g =
      Units.mk0 (p : S) (by exact_mod_cast (Fact.out : p.Prime).ne_zero) := by
    apply Units.ext
    apply e.injective
    change e (AlgebraInvolution.Points.multiplier σ.rationalInvolution S (t * u) : S) = e (p : S)
    rw [map_mul, hu.1, mul_one, ht.1, ha.1, zpow_one, map_natCast]
  have hGG : G₀.val * starS G₀.val = algebraMap S R (p : S) := by
    have hg' := ((σ.rationalInvolution.baseChange S).mem_similitudes_iff g.1).mp g.2
    change G₀.val * starS G₀.val = algebraMap S R (AlgebraInvolution.Points.multiplier σ.rationalInvolution S g : S) at hg'
    rwa [hmult] at hg'
  have hGG' : starS G₀.val * G₀.val = algebraMap S R (p : S) := by
    have he := congrArg (fun y : R => (G₀⁻¹ : Rˣ).val * y) hGG
    rw [← mul_assoc, Units.inv_mul, one_mul] at he
    rw [he, ← Algebra.commutes (p : S) (G₀⁻¹ : Rˣ).val, mul_assoc, Units.inv_mul, mul_one]
  have hiso : starS (G₀.val * Q) * (G₀.val * Q) = 0 := by
    rw [AlgebraInvolution.apply_mul, hstarQ,
      mul_assoc P (starS G₀.val) (G₀.val * Q), ← mul_assoc (starS G₀.val) G₀.val Q, hGG',
      ← Algebra.smul_def, mul_smul_comm, hpq, smul_zero]
  have hstarX : starS X = -X := skew_of_isotropic_graph hpq hqp hPX hXQ hstarQ hstarP
    (show IsUnit d.val from d.isUnit) hGQ hiso
  have hX_strict (i : K →+* ℂ) : ∀ k l, l ≤ k → coords X i k l = 0 := by
    have hs : ∀ k l, l ≤ k → (Matrix.diagonal (I₁ i) * coords G₀.val i * Matrix.diagonal (I₀ i)) k l = 0 := by
      intro k l hkl
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      rcases eq_or_lt_of_le hkl with h | h
      · subst l
        by_cases hk : k ∈ U i <;> simp [I₁, I₀, hk]
      · rw [hG_upper i h, mul_zero, zero_mul]
    simp only [X, map_mul, Pi.mul_apply, hP, hQ]
    exact strictlyUpper_mul_upper hs (unitriangular_inv C e (x := d) hD₀ i).1
  have hrad : X ∈ skewRadical hΦ C e a := by
    refine ⟨fun i k l hkl => ?_, hstarX⟩
    by_cases hk : k ∈ U i
    · by_cases hl : l ∈ U i
      · rw [← hXQ, map_mul, Pi.mul_apply, hQ, Matrix.mul_diagonal, show I₀ i l = 0 by simp only [I₀, hl, ↓reduceIte], mul_zero]
      · exact hX_strict i k l (le_of_not_gt (fun he => hkl ⟨hk, hl, he⟩))
    · rw [← hPX, map_mul, Pi.mul_apply, hP, Matrix.diagonal_mul, show I₁ i k = 0 by simp only [I₁, hk, ↓reduceIte], zero_mul]
  let x : skewRadical hΦ C e a := ⟨X, hrad⟩
  let v : G := t⁻¹ * (radicalPoint hΦ C e a x)⁻¹ * g
  let V := pointTensorUnit v
  have hv : IsUpperUnipotent C e v := by
    have he : v = (t⁻¹ * (radicalPoint hΦ C e a x)⁻¹ * t) * u := by dsimp only [v, g]; group
    rw [he, radicalPoint_neg, radicalPoint_conjugate hΦ C e ht ha hn]
    exact upperUnipotent_mul C e (radicalPoint_upper hΦ C e a _) hu
  have hV : V.val = (T⁻¹ : Rˣ).val * (1 - X) * G₀.val := by
    simp only [V, v, map_mul, Units.val_mul, radicalPoint_inv_val]
    rw [map_inv]
  have hVi : (V⁻¹ : Rˣ).val = (G₀⁻¹ : Rˣ).val * (1 + X) * T.val := by
    simp only [V, v, map_mul, mul_inv_rev, map_inv, inv_inv, Units.val_mul, radicalPoint_val, x, mul_assoc]
    rfl
  have hVQ : V.val * Q = Q * d.val := by
    have hQX' : (1 - X) * (Q + X) = Q := by
      rw [sub_mul, one_mul, mul_add, hXQ, hX2, add_zero, add_sub_cancel_right]
    calc
      V.val * Q = (T⁻¹ : Rˣ).val * ((1 - X) * (G₀.val * Q)) := by rw [hV]; simp only [mul_assoc]
      _ = Q * d.val := by rw [hGQ, ← mul_assoc (1 - X), hQX', ← mul_assoc, hTinv_Q]
  have hPVQ : P * V.val * Q = 0 := by rw [mul_assoc, hVQ, ← mul_assoc, hpq, zero_mul]
  have hQV : Q * V.val ∈ O := by
    rw [hV, ← mul_assoc Q, ← mul_assoc Q, hQ_Tinv, mul_sub, mul_one, hQX, sub_zero]
    exact mul_mem hQO hg
  let b : R := (V⁻¹ : Rˣ).val * P + Q
  have hbO : b ∈ O := by
    have he : (V⁻¹ : Rˣ).val * P = ((p : S) • (G₀⁻¹ : Rˣ).val) * P := by
      rw [hVi, mul_assoc ((G₀⁻¹ : Rˣ).val * (1 + X)), hT_P, mul_smul_comm,
        mul_assoc, add_mul, one_mul, hXP, add_zero, ← smul_mul_assoc]
    show (V⁻¹ : Rˣ).val * P + Q ∈ O
    rw [he]
    exact add_mem (mul_mem hgi hPO) hQO
  have hbU : Unitriangular C e b := by
    have hvU : Unitriangular C e V.val := fun i => ⟨fun _ _ hkl => hv.2.2 i _ _ hkl, hv.2.1 i⟩
    have hvI := unitriangular_inv C e (x := V) hvU
    intro i
    simp only [b]
    rw [map_add, Pi.add_apply, map_mul, Pi.mul_apply, hP, hQ]
    refine ⟨((hvI i).1.mul (Matrix.blockTriangular_diagonal _)).add (Matrix.blockTriangular_diagonal _), ?_⟩
    intro k
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, (hvI i).2, one_mul]
    by_cases hk : k ∈ U i <;> simp [I₁, I₀, hk]
  let bi := ((unitriangularUnit C e b hbU)⁻¹ : Rˣ).val
  have hbiO : bi ∈ O := unitriangularUnit_inv_integral C e hbU hbO
  have hPVb : (P * V.val) * b = P := by
    show (P * V.val) * ((V⁻¹ : Rˣ).val * P + Q) = P
    rw [mul_add, hPVQ, add_zero, mul_assoc P V.val, ← mul_assoc V.val,
      Units.mul_inv, one_mul, hpp]
  have hPV : P * V.val ∈ O := by
    have he := congrArg (fun y : R => y * bi) hPVb
    have he' : b * bi = 1 := (unitriangularUnit C e b hbU).mul_inv
    rw [mul_assoc, he', mul_one] at he
    rw [he]
    exact mul_mem hPO hbiO
  have hVO : V.val ∈ O := by
    rw [← one_mul V.val, ← hpqsum, add_mul]
    exact add_mem hPV hQV
  refine ⟨x, mul_mem (mul_mem (mul_mem hPO hg) hQO) hdiO, v, ?_, ?_⟩
  · have hU : Unitriangular C e V.val := fun i => ⟨fun _ _ hkl => hv.2.2 i _ _ hkl, hv.2.1 i⟩
    exact ⟨hVO, inv_mem_matrixOrder_of_unitriangular C e hU hVO⟩
  · dsimp only [v, g]
    group

end GraphExtraction

section Fibres

variable [Module.Finite ℚ A] {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D)

private local instance (X : PadicField.{uU} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

local notation "S" => D.extension.field.Carrier
local notation "e" => D.extension.embedding.restrictScalars ℚ
local notation "C" => D.geometric
local notation "G" => D.ExtensionPoints
local notation "J" => D.extensionSubgroup
local notation "R" => S ⊗[ℚ] A

/-- The cosets in the support carrying the indicated Iwasawa exponent. -/
abbrev MinusculeFibre (a : Cocharacter E n) :=
  {q : G ⧸ J // q ∈ D.phi.val.support ∧ B.extensionIwasawa.exponent q = a}

variable {a : Cocharacter E n} {t : D.ExtensionPoints}
variable (hn : 0 < n)
variable (ht : IsCocharacterPoint hΦ D.geometric (D.extension.embedding.restrictScalars ℚ) a t)
variable (ha : IsMinusculeExponent hΦ nfun a)
variable (hSupport : (t : D.ExtensionPoints ⧸ D.extensionSubgroup) ∈ D.phi.val.support)

/-- Integral skew radical entries give a coset in the indicated fibre. -/
def radicalCoset (x : skewRadical hΦ C e a) (hx : (x : R) ∈ matrixOrder C e) :
    MinusculeFibre hΦ D B a := by
  let u := radicalPoint hΦ C e a x
  let q : G ⧸ J := ((u * t : G) : G ⧸ J)
  refine ⟨q, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (phi_mem_support_iff D).mp hSupport
    have hu : u ∈ J := (radicalPoint_mem_level_iff hΦ C e a x).mpr hx
    apply (phi_mem_support_iff D).mpr
    refine ⟨⟨u * (k : G), mul_mem hu k.property⟩, QuotientGroup.eq.mpr ?_⟩
    have h := QuotientGroup.eq.mp hk
    change (u * t)⁻¹ * (u * (k : G) * D.representative) ∈ J
    convert h using 1
    group
  · apply (B.extensionIwasawa.exponent_spec q a).mpr
    refine ⟨t, radicalPoint hΦ C e a ((p : S)⁻¹ • x), ht, radicalPoint_upper hΦ C e a _, ?_⟩
    rw [← radicalPoint_conjugate hΦ C e ht ha hn]
    show ((u * t : G) : G ⧸ J) = _
    congr 1
    dsimp only [u]
    group

/-- The graph calculation gives a representative of every coset in the fibre. -/
theorem exists_radicalCoset (q : MinusculeFibre hΦ D B a) :
    ∃ (x : skewRadical hΦ C e a) (hx : (x : R) ∈ matrixOrder C e),
      radicalCoset hΦ D B hn ht ha hSupport x hx = q := by
  obtain ⟨t', u, ht', hu, huq⟩ := (B.extensionIwasawa.exponent_spec q.val a).mp q.property.2
  have he : t' = t := pointMatrices_injective C e hn (funext fun i =>
    (cocharacterPoint_coordinates hΦ C e ht' i).trans (cocharacterPoint_coordinates hΦ C e ht i).symm)
  subst t'
  have hmem : ((t * u : G) : G ⧸ J) ∈ D.phi.val.support := huq ▸ q.property.1
  obtain ⟨h, hi⟩ := phi_orders D hmem
  obtain ⟨x, hx, v, hv, heq⟩ := exists_integral_radical_factor hΦ C e hn ht ha hu h hi
  refine ⟨x, hx, Subtype.ext ?_⟩
  rw [huq, heq]
  apply QuotientGroup.eq.mpr
  change (radicalPoint hΦ C e a x * t)⁻¹ * (radicalPoint hΦ C e a x * t * v) ∈ J
  rw [inv_mul_cancel_left]
  exact hv

/-- Two skew graph representatives agree exactly when their difference is
integral after division by the prime. -/
theorem radicalCoset_eq_iff (x y : skewRadical hΦ C e a)
    (hx : (x : R) ∈ matrixOrder C e) (hy : (y : R) ∈ matrixOrder C e) :
    radicalCoset hΦ D B hn ht ha hSupport x hx = radicalCoset hΦ D B hn ht ha hSupport y hy ↔
      (p : S)⁻¹ • ((y - x : skewRadical hΦ C e a) : R) ∈ matrixOrder C e := by
  rw [Subtype.ext_iff]
  change ((radicalPoint hΦ C e a x * t : G) : G ⧸ J) =
    ((radicalPoint hΦ C e a y * t : G) : G ⧸ J) ↔ _
  rw [QuotientGroup.eq,
    show (radicalPoint hΦ C e a x * t)⁻¹ * (radicalPoint hΦ C e a y * t) =
      t⁻¹ * ((radicalPoint hΦ C e a x)⁻¹ * radicalPoint hΦ C e a y) * t from by group,
    radicalPoint_inv_mul, radicalPoint_conjugate hΦ C e ht ha hn, radicalPoint_mem_level_iff]
  rfl

end Fibres

end Langlands.Shimura.KottwitzLocal
