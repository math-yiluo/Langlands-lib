import Langlands.Shimura.Unitary.KottwitzSatakeCocharacterPoints

/-! # Regular diagonal points in cocharacter cosets -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable {C : GeometricChart c θ} {e : S →ₐ[ℚ] PadicAlgCl p}

local notation "G" => σ.rationalInvolution.Points S

/-- A diagonal point whose diagonal entries are pairwise distinct at every
geometric embedding. -/
def IsRegularDiagonalPoint (t : G) : Prop :=
  ∀ i, ∃ d : Fin n → PadicAlgCl p, Function.Injective d ∧
    pointMatrices C e t i = Matrix.diagonal d

theorem IsRegularDiagonalPoint.diagonal {t : G} (ht : IsRegularDiagonalPoint (C := C) (e := e) t) :
    ∀ i, ∃ d, pointMatrices C e t i = Matrix.diagonal d := by
  intro i
  obtain ⟨d, _, hd⟩ := ht i
  exact ⟨d, hd⟩

private def diagonalUnitExponent (k : Fin n) : ℤ := (n : ℤ) - 1 - 2 * (k : ℤ)

private theorem diagonalUnitExponent_rev (k : Fin n) :
    diagonalUnitExponent (Fin.rev k) = -diagonalUnitExponent k := by
  simp only [diagonalUnitExponent, Fin.val_rev]
  omega

private theorem diagonalUnitExponent_injective : Function.Injective (@diagonalUnitExponent n) := by
  intro k l he
  apply Fin.ext
  unfold diagonalUnitExponent at he
  omega

private def diagonalUnitMatrix (z : ℤ) : Matrix (Fin n) (Fin n) (PadicAlgCl p) :=
  Matrix.diagonal fun k => ((p : PadicAlgCl p) + 1) ^ (z * diagonalUnitExponent k)

private theorem norm_prime_add_one : ‖(p : PadicAlgCl p) + 1‖ = 1 := by
  have hp := (prime_norm_pos_lt_one (p := p)).2
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hp.ne),
    norm_one, max_eq_right hp.le]

private theorem diagonalUnitMatrix_mul_neg (z : ℤ) :
    diagonalUnitMatrix (n := n) (p := p) z * diagonalUnitMatrix (-z) = 1 := by
  have hne : (p : PadicAlgCl p) + 1 ≠ 0 := by
    intro h
    simpa [h] using norm_prime_add_one (p := p)
  rw [diagonalUnitMatrix, diagonalUnitMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  rw [← zpow_add₀ hne, neg_mul, add_neg_cancel, zpow_zero]

private theorem diagonalUnitMatrix_mem_range (z : ℤ) (k l : Fin n) :
    diagonalUnitMatrix (p := p) z k l ∈ Set.range (algebraMap (Padic p) (PadicAlgCl p)) := by
  by_cases h : k = l
  · subst l
    exact ⟨((p : Padic p) + 1) ^ (z * diagonalUnitExponent k), by
      simp [diagonalUnitMatrix, map_zpow₀]⟩
  · exact ⟨0, by simp [diagonalUnitMatrix, Matrix.diagonal_apply_ne _ h]⟩

private theorem diagonalUnitMatrix_mem_integers (z : ℤ) (k l : Fin n) :
    diagonalUnitMatrix (p := p) z k l ∈ geometricIntegers p := by
  by_cases h : k = l
  · subst l
    simp [diagonalUnitMatrix, mem_geometricIntegers_iff_norm_le_one, norm_zpow,
      norm_prime_add_one]
  · rw [diagonalUnitMatrix, Matrix.diagonal_apply_ne _ h]
    exact zero_mem _

private theorem exists_diagonalUnit_of_descent (hn : 0 < n)
    (hdescend : ∀ z : ℤ, ∃ x : S ⊗[ℚ] A, C.coordinatesOver e x =
      fun _ => diagonalUnitMatrix (p := p) z) :
    ∃ b ∈ integralLevel C e, ∀ i, pointMatrices C e b i = diagonalUnitMatrix (p := p) 1 := by
  obtain ⟨x, hx⟩ := hdescend 1
  obtain ⟨y, hy⟩ := hdescend (-1)
  have hxy : x * y = 1 := C.coordinatesOver_injective e (by
    rw [map_mul, hx, hy, map_one]
    funext i
    exact diagonalUnitMatrix_mul_neg 1)
  have hyx : y * x = 1 := C.coordinatesOver_injective e (by
    rw [map_mul, hx, hy, map_one]
    funext i
    change diagonalUnitMatrix (n := n) (p := p) (-1) * diagonalUnitMatrix 1 = 1
    simpa only [neg_neg] using diagonalUnitMatrix_mul_neg (n := n) (p := p) (-1))
  have hstar : σ.rationalInvolution.baseChange S x = y := C.coordinatesOver_injective e (by
    funext i
    ext k l
    rw [C.coordinatesOver_involution e hn, hx, hy]
    by_cases h : k = l
    · subst l
      simp only [diagonalUnitMatrix, Matrix.diagonal_apply_eq, diagonalUnitExponent_rev,
        one_mul, neg_mul]
    · have hrev : Fin.rev l ≠ Fin.rev k := fun he => h (Fin.rev_inj.mp he).symm
      simp only [diagonalUnitMatrix, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ hrev])
  let b : G := ⟨(⟨x, y, hxy, hyx⟩, 1), by
    rw [(σ.rationalInvolution.baseChange S).mem_similitudes_iff]
    change x * σ.rationalInvolution.baseChange S x = algebraMap S (S ⊗[ℚ] A) (1 : S)
    rw [hstar, hxy, map_one]⟩
  refine ⟨b, (mem_integralLevel_iff C e b).mpr ?_, fun i => congrFun hx i⟩
  change (∀ i k l, C.coordinatesOver e x i k l ∈ geometricIntegers p) ∧
    (∀ i k l, C.coordinatesOver e y i k l ∈ geometricIntegers p)
  rw [hx, hy]
  exact ⟨fun _ => diagonalUnitMatrix_mem_integers 1, fun _ => diagonalUnitMatrix_mem_integers (-1)⟩

private theorem prime_add_one_zpow_injective :
    Function.Injective (fun z : ℤ => ((p : PadicAlgCl p) + 1) ^ z) := by
  intro a b hab
  have hq : ((p : ℚ) + 1) ^ a = ((p : ℚ) + 1) ^ b :=
    (algebraMap ℚ (PadicAlgCl p)).injective (by simpa only [map_zpow₀, map_add, map_natCast,
      map_one] using hab)
  have hr := congrArg (algebraMap ℚ ℝ) hq
  simp only [map_zpow₀, map_add, map_natCast, map_one] at hr
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact zpow_right_injective₀ (by positivity) (by linarith) hr

private theorem regular_mul_diagonalUnit {a : Cocharacter E n} {t b : G}
    (ht : IsCocharacterPoint hΦ C e a t)
    (hb : ∀ i, pointMatrices C e b i = diagonalUnitMatrix (p := p) 1) :
    IsRegularDiagonalPoint (C := C) (e := e) (b * t) := by
  intro i
  let d (k : Fin n) := ((p : PadicAlgCl p) + 1) ^ diagonalUnitExponent k *
    (p : PadicAlgCl p) ^ labelledExponent hΦ a i k
  refine ⟨d, ?_, ?_⟩
  · intro k l hkl
    have hnorm := congrArg norm hkl
    simp only [d, norm_mul, norm_zpow, norm_prime_add_one, one_zpow, one_mul] at hnorm
    have hexp := zpow_right_injective₀ (prime_norm_pos_lt_one (p := p)).1
      (prime_norm_pos_lt_one (p := p)).2.ne hnorm
    change (((p : PadicAlgCl p) + 1) ^ diagonalUnitExponent k) *
        (p : PadicAlgCl p) ^ labelledExponent hΦ a i k =
      (((p : PadicAlgCl p) + 1) ^ diagonalUnitExponent l) *
        (p : PadicAlgCl p) ^ labelledExponent hΦ a i l at hkl
    rw [hexp] at hkl
    have hp : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact diagonalUnitExponent_injective
      (prime_add_one_zpow_injective (mul_right_cancel₀ (zpow_ne_zero _ hp) hkl))
  · rw [pointMatrices_mul, hb i, cocharacterPoint_coordinates hΦ C e ht, diagonalUnitMatrix,
      Matrix.diagonal_mul_diagonal]
    simp only [one_mul, d]

private theorem norm_mul_diagonalUnit {a : Cocharacter E n} {t b : G}
    (ht : IsCocharacterPoint hΦ C e a t)
    (hb : ∀ i, pointMatrices C e b i = diagonalUnitMatrix (p := p) 1) :
    ∀ i k, ‖pointMatrices C e (b * t) i k k‖ =
      ‖(p : PadicAlgCl p)‖ ^ labelledExponent hΦ a i k := by
  intro i k
  rw [pointMatrices_mul, hb i, cocharacterPoint_coordinates hΦ C e ht, diagonalUnitMatrix,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
  simp only [one_mul, norm_mul, norm_zpow, norm_prime_add_one, one_zpow]

variable [Module.Finite ℚ A]

private local instance (F : PadicField.{uS} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- Left multiplication by an integral diagonal point makes a cocharacter
point regular over an unramified extension and preserves its diagonal norms. -/
theorem exists_regular_mul_extensionCocharacterPoint (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) {r : ℕ}
    (X : FrobeniusExtension.{uS} p r) {a : Cocharacter E n}
    {t : σ.rationalInvolution.Points X.field.Carrier}
    (ht : IsCocharacterPoint hΦ C (X.embedding.restrictScalars ℚ) a t) :
    ∃ b ∈ integralLevel C (X.embedding.restrictScalars ℚ),
      IsRegularDiagonalPoint (C := C) (e := X.embedding.restrictScalars ℚ) (b * t) ∧
      ∀ i k, ‖pointMatrices C (X.embedding.restrictScalars ℚ) (b * t) i k k‖ =
        ‖(p : PadicAlgCl p)‖ ^ labelledExponent hΦ a i k := by
  obtain ⟨b, hb, hdiag⟩ := exists_diagonalUnit_of_descent (C := C)
    (e := X.embedding.restrictScalars ℚ) hn (fun z => C.exists_coordinatesOver_eq hn hunr X _
      (fun _ => diagonalUnitMatrix_mem_range z) (fun _ => rfl))
  exact ⟨b, hb, regular_mul_diagonalUnit ht hdiag, norm_mul_diagonalUnit ht hdiag⟩

/-- Left multiplication by an integral diagonal point makes a cocharacter
point regular over the base field and preserves its diagonal norms. -/
theorem exists_regular_mul_baseCocharacterPoint (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) {a : Cocharacter E n}
    {t : σ.rationalInvolution.Points (BaseField p)}
    (ht : IsCocharacterPoint hΦ C (baseEmbedding p) a t) :
    ∃ b ∈ c.level, IsRegularDiagonalPoint (C := C) (e := baseEmbedding p) (b * t) ∧
      ∀ i k, ‖pointMatrices C (baseEmbedding p) (b * t) i k k‖ =
        ‖(p : PadicAlgCl p)‖ ^ labelledExponent hΦ a i k := by
  rw [← integralLevel_base C]
  obtain ⟨b, hb, hdiag⟩ := exists_diagonalUnit_of_descent (C := C) (e := baseEmbedding p) hn
    (fun z => C.exists_coordinatesOver_base_eq hn hunr _ (fun _ => diagonalUnitMatrix_mem_range z)
      (fun _ => rfl))
  exact ⟨b, hb, regular_mul_diagonalUnit ht hdiag, norm_mul_diagonalUnit ht hdiag⟩

end Langlands.Shimura.KottwitzLocal
