import Langlands.Shimura.Unitary.KottwitzMinusculeSupport
import Langlands.Shimura.Unitary.KottwitzSplitChartFactorConcordance

/-! # Diagonal points of Frobenius-fixed cocharacters -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Weil.Local

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {C : GeometricChart c θ}

private local instance (F : PadicField.{uS} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

private def rationalFrobeniusExtension (p : ℕ) [Fact p.Prime] : FrobeniusExtension.{0} p 1 where
  field := PadicField.rational p
  localData := (PadicField.rational p).canonicalTopologicalData
  unramified := rational_canonical_ramificationIndex
  embedding := Algebra.ofId (Padic p) (PadicAlgCl p)
  frobenius := 1
  cyclic := by
    change Langlands.BaseChange.IsCyclicAlgebra (1 : Padic p ≃ₐ[Padic p] Padic p) 1
    refine ⟨inferInstance, Module.finrank_self _, inferInstance, orderOf_one, ?_⟩
    intro x _
    exact ⟨x, by simp⟩
  arithmetic x := ((geometricFrobenius p).symm.commutes x).symm

/-- Diagonal or other matrix tuples with base-field entries that are constant
on geometric Frobenius orbits descend to tensors over the chart's base field. -/
theorem GeometricChart.exists_coordinatesOver_base_eq (C : GeometricChart c θ)
    [Module.Finite ℚ A] (hn : 0 < n) (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (M : (K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p))
    (hM : ∀ i k l, M i k l ∈ Set.range (algebraMap (Padic p) (PadicAlgCl p)))
    (hF : ∀ i, M (frobeniusPerm K p θ i) = M i) :
    ∃ x : BaseField p ⊗[ℚ] A, C.coordinatesOver (baseEmbedding p) x = M := by
  let X := rationalFrobeniusExtension p
  obtain ⟨x, hx⟩ := C.exists_coordinatesOver_eq hn hunr X M hM (by simpa using hF)
  let f : X.field.Carrier →ₐ[ℚ] BaseField p := (baseFieldEquiv p).symm.toAlgHom
  have hf : (baseEmbedding p).comp f = X.embedding.restrictScalars ℚ := by
    ext y
    change algebraMap (Padic p) (PadicAlgCl p) (baseFieldEquiv p ((baseFieldEquiv p).symm y)) =
      algebraMap (Padic p) (PadicAlgCl p) y
    exact congrArg (algebraMap (Padic p) (PadicAlgCl p))
      ((baseFieldEquiv p).apply_symm_apply y)
  refine ⟨AlgebraInvolution.changeCoefficients f x, ?_⟩
  change C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p)
    (AlgebraInvolution.changeCoefficients f x)) = M
  rw [← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp, hf]
  exact hx

private def cocharacterDiagonalPower (a : Cocharacter E n) (z : ℤ) :
    (K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p) :=
  fun i => Matrix.diagonal fun k => (p : PadicAlgCl p) ^ (z * labelledExponent hΦ a i k)

private theorem cocharacterDiagonalPower_mem_range (a : Cocharacter E n) (z : ℤ)
    (i : K →+* ℂ) (k l : Fin n) :
    cocharacterDiagonalPower (p := p) (hΦ := hΦ) a z i k l ∈
      Set.range (algebraMap (Padic p) (PadicAlgCl p)) := by
  by_cases h : k = l
  · subst l
    exact ⟨(p : Padic p) ^ (z * labelledExponent hΦ a i k), by
      simp [cocharacterDiagonalPower, map_zpow₀]⟩
  · exact ⟨0, by simp [cocharacterDiagonalPower, Matrix.diagonal_apply_ne _ h]⟩

private theorem exists_cocharacterPoint_of_diagonalPowers
    {S : Type uS} [Field S] [Algebra ℚ S] (e : S →ₐ[ℚ] PadicAlgCl p)
    (hn : 0 < n) (a : Cocharacter E n) (x y : S ⊗[ℚ] A)
    (hx : C.coordinatesOver e x = cocharacterDiagonalPower (hΦ := hΦ) a 1)
    (hy : C.coordinatesOver e y = cocharacterDiagonalPower (hΦ := hΦ) a (-1)) :
    ∃ t : σ.rationalInvolution.Points S, IsCocharacterPoint hΦ C e a t := by
  have hp : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpS : (p : S) ≠ 0 := by
    intro h
    apply hp
    simpa only [map_natCast, map_zero] using congrArg e h
  let μ : Sˣ := Units.mk0 (p : S) hpS ^ a.1
  have hμ : e (μ : S) = (p : PadicAlgCl p) ^ a.1 := by
    simp only [μ, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀, map_natCast]
  have hmul (j k : ℤ) :
      cocharacterDiagonalPower (p := p) (hΦ := hΦ) a j *
        cocharacterDiagonalPower (p := p) (hΦ := hΦ) a k =
      cocharacterDiagonalPower (p := p) (hΦ := hΦ) a (j + k) := by
    funext i
    simp only [cocharacterDiagonalPower, Pi.mul_apply, Matrix.diagonal_mul_diagonal,
      add_mul, zpow_add₀ hp]
  have hzero : cocharacterDiagonalPower (p := p) (hΦ := hΦ) a 0 = 1 := by
    funext i
    simp [cocharacterDiagonalPower, Matrix.diagonal_one]
  have hxy : x * y = 1 := C.coordinatesOver_injective e (by
    rw [map_mul, hx, hy, hmul, map_one]
    simpa using hzero)
  have hyx : y * x = 1 := C.coordinatesOver_injective e (by
    rw [map_mul, hx, hy, hmul, map_one]
    simpa using hzero)
  have hstar :
      C.coordinatesOver e (σ.rationalInvolution.baseChange S x) =
        fun i => Matrix.diagonal fun k => (p : PadicAlgCl p) ^ (a.1 - labelledExponent hΦ a i k) := by
    funext i
    ext k l
    rw [C.coordinatesOver_involution e hn, hx]
    by_cases h : k = l
    · subst l
      simp only [cocharacterDiagonalPower, Matrix.diagonal_apply_eq, one_mul,
        labelledExponent_conj, Fin.rev_rev]
    · have hrev : l.rev ≠ k.rev := fun hkl => h (Fin.rev_inj.mp hkl).symm
      simp only [cocharacterDiagonalPower, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ hrev]
  have hsim : x * σ.rationalInvolution.baseChange S x = algebraMap S (S ⊗[ℚ] A) (μ : S) :=
    C.coordinatesOver_injective e (by
      rw [map_mul, hx, hstar]
      funext i
      simp only [Pi.mul_apply, cocharacterDiagonalPower, one_mul, C.coordinatesOver_scalar,
        hμ, Matrix.diagonal_mul_diagonal, ← zpow_add₀ hp, add_sub_cancel])
  let t : σ.rationalInvolution.Points S :=
    ⟨(⟨x, y, hxy, hyx⟩, μ), ((σ.rationalInvolution.baseChange S).mem_similitudes_iff _).mpr hsim⟩
  refine ⟨t, hμ, fun i => ?_⟩
  have ht : pointMatrices C e t = cocharacterDiagonalPower (hΦ := hΦ) a 1 := hx
  rw [ht]
  simp only [cocharacterDiagonalPower, one_mul, labelledExponent, Equiv.symm_apply_apply]

variable [Module.Finite ℚ A]

/-- Every cocharacter fixed by the extension Frobenius has a diagonal point
over the extension. -/
theorem exists_extensionCocharacterPoint (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) {r : ℕ}
    (X : FrobeniusExtension.{uS} p r) {a : Cocharacter E n}
    (ha : cocharPullback n (frobeniusCMPerm hΦ θ ^ r) a = a) :
    ∃ t : σ.rationalInvolution.Points X.field.Carrier,
      IsCocharacterPoint hΦ C (X.embedding.restrictScalars ℚ) a t := by
  have hF := (labelledExponent_frobenius_iff hΦ r a).mp ha
  have hdescend (z : ℤ) := C.exists_coordinatesOver_eq hn hunr X
    (cocharacterDiagonalPower (p := p) (hΦ := hΦ) a z)
    (cocharacterDiagonalPower_mem_range a z) (fun i => by
      simp only [cocharacterDiagonalPower, hF i])
  obtain ⟨x, hx⟩ := hdescend 1
  obtain ⟨y, hy⟩ := hdescend (-1)
  exact exists_cocharacterPoint_of_diagonalPowers (X.embedding.restrictScalars ℚ) hn a x y hx hy

/-- Every cocharacter fixed by geometric Frobenius has a diagonal point
over the base field. -/
theorem exists_baseCocharacterPoint (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) {a : Cocharacter E n}
    (ha : cocharPullback n (frobeniusCMPerm hΦ θ) a = a) :
    ∃ t : σ.rationalInvolution.Points (BaseField p),
      IsCocharacterPoint hΦ C (baseEmbedding p) a t := by
  have hF := (labelledExponent_frobenius_iff hΦ 1 a).mp (by simpa using ha)
  simp only [pow_one] at hF
  have hdescend (z : ℤ) := C.exists_coordinatesOver_base_eq hn hunr
    (cocharacterDiagonalPower (p := p) (hΦ := hΦ) a z)
    (cocharacterDiagonalPower_mem_range a z) (fun i => by
      simp only [cocharacterDiagonalPower, hF i])
  obtain ⟨x, hx⟩ := hdescend 1
  obtain ⟨y, hy⟩ := hdescend (-1)
  exact exists_cocharacterPoint_of_diagonalPowers (baseEmbedding p) hn a x y hx hy

/-- The diagonal point at \(p\) of a fixed cocharacter over an unramified extension. -/
def extensionCocharacterPoint (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) {r : ℕ}
    (X : FrobeniusExtension.{uS} p r) {a : Cocharacter E n}
    (ha : cocharPullback n (frobeniusCMPerm hΦ θ ^ r) a = a) :
    σ.rationalInvolution.Points X.field.Carrier :=
  Classical.choose (exists_extensionCocharacterPoint (C := C) hn hunr X ha)

theorem extensionCocharacterPoint_spec (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) {r : ℕ}
    (X : FrobeniusExtension.{uS} p r) {a : Cocharacter E n}
    (ha : cocharPullback n (frobeniusCMPerm hΦ θ ^ r) a = a) :
    IsCocharacterPoint hΦ C (X.embedding.restrictScalars ℚ) a
      (extensionCocharacterPoint (C := C) hn hunr X ha) :=
  Classical.choose_spec (exists_extensionCocharacterPoint (C := C) hn hunr X ha)

end Langlands.Shimura.KottwitzLocal
