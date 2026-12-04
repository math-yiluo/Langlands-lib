import Langlands.Shimura.Unitary.SimilitudeLieChart
import Langlands.Shimura.Unitary.SimilitudeStabilizerChart
import Langlands.Shimura.Unitary.DefinitePositivity

/-! # The stabilizer Lie algebra and adjoint actions in the Harris chart -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "B" => ℝ ⊗[ℚ] A
local notation "G" => D.rationalInvolution.Points ℝ
local notation "H" => HarrisLieAlgebra n I
local notation "τ" => D.rationalInvolution.baseChange ℝ
local notation "ν" => (τ).lieMultiplier D.injective_algebraMap_real
local notation "e" => D.realMatrixEquiv C
local notation "φ" => D.complexLieChartEquiv C
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "h₀" => (harrisArchimedeanHom n I d).hom
local notation "Kₘ" => harrisKAlgebra n I d
local notation "J" => signatureMatrix n (n - 1)

private theorem correctedComplexHom_I (r : ℕ) :
    correctedComplexHom n r Complex.I = (-Complex.I) • signatureMatrix n r := by
  rw [correctedComplexHom_apply]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, signatureMatrix, smul_eq_mul]
    split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ hab, signatureMatrix]

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem mem_harrisKAlgebra_iff_commutes (x : H) :
    x ∈ Kₘ ↔ ∀ z : ℂ, x.matrices * h₀ z = h₀ z * x.matrices := by
  have hI (i : I) : h₀ Complex.I i =
      (-Complex.I) • signatureMatrix n (if i = d then n - 1 else n) :=
    correctedComplexHom_I _
  change x.matrices d * J = J * x.matrices d ↔ _
  constructor
  · intro hx z
    have hX : x.matrices * h₀ Complex.I = h₀ Complex.I * x.matrices := by
      funext i
      rw [Pi.mul_apply, Pi.mul_apply, hI, Matrix.smul_mul, Matrix.mul_smul]
      by_cases hi : i = d
      · subst i
        simp only [ite_true, hx]
      · simp only [hi, ↓reduceIte, signatureMatrix_self, mul_one, one_mul]
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simpa only [Algebra.smul_def, Complex.coe_algebraMap, mul_one] using z.re_add_im.symm
    rw [hz]
    simp only [map_add, map_smul, map_one]
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_one, one_mul, hX]
  · intro hx
    have h := congrFun (hx Complex.I) d
    rw [Pi.mul_apply, Pi.mul_apply, hI] at h
    simp only [↓reduceIte, Matrix.smul_mul, Matrix.mul_smul] at h
    exact smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) h

private theorem complexLieChartEquiv_one_tmul_mem_harrisKAlgebra (X : D.realLieAlgebra) :
    φ ((1 : ℂ) ⊗ₜ[ℝ] X) ∈ Kₘ ↔ X ∈ D.archimedeanCentralizerLie C := by
  rw [mem_harrisKAlgebra_iff_commutes D C, complexLieChartEquiv_tmul, one_smul]
  change (∀ z : ℂ, e X * h₀ z = h₀ z * e X) ↔
    ∀ z : ℂ, (X : B) * D.kottwitzRealHom C z = D.kottwitzRealHom C z * (X : B)
  constructor
  · intro h z
    apply (e).injective
    rw [map_mul, map_mul, D.realMatrixEquiv_kottwitzRealHom C]
    exact h (star z)
  · intro h z
    have hz := congrArg e (h (star z))
    rwa [map_mul, map_mul, D.realMatrixEquiv_kottwitzRealHom C, star_star] at hz

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem harrisLieConjugation_mem_kAlgebra {x : H} (hx : x ∈ Kₘ) :
    harrisLieConjugation n I d x ∈ Kₘ := by
  change x.matrices d * J = J * x.matrices d at hx
  have hs : star (x.matrices d) * J = J * star (x.matrices d) := by
    simpa only [star_mul, signatureMatrix_star] using congrArg star hx.symm
  have hinv : harrisArchimedeanInvolution n I d x.matrices d =
      J * star (x.matrices d) * J := by
    change signatureAdjoint n (if d = d then n - 1 else n) (x.matrices d) = _
    simp only [↓reduceIte]
    rw [signatureAdjoint, AlgebraInvolution.adjoint_apply]
    rfl
  have hAdj : (J * star (x.matrices d) * J) * J = J * (J * star (x.matrices d) * J) := by
    calc (J * star (x.matrices d) * J) * J = J * star (x.matrices d) * (J * J) :=
          mul_assoc _ _ _
      _ = J * star (x.matrices d) := by rw [signatureMatrix_sq, mul_one]
      _ = (J * J) * (J * star (x.matrices d)) := by rw [signatureMatrix_sq, one_mul]
      _ = J * (J * (J * star (x.matrices d))) := by rw [mul_assoc]
      _ = J * (J * (star (x.matrices d) * J)) := by rw [hs]
      _ = J * (J * star (x.matrices d) * J) := by rw [mul_assoc J (star (x.matrices d)) J]
  change (harrisLieConjugation n I d x).matrices d * J =
    J * (harrisLieConjugation n I d x).matrices d
  rw [harrisLieConjugation_matrices, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, hinv,
    sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hAdj]

/-- The chart maps the complexified Lie algebra of the actual archimedean
stabilizer onto the matrix stabilizer Lie algebra. -/
theorem complexLieChartEquiv_map_centralizer :
    (D.complexArchimedeanCentralizerLie C).map (φ : D.complexLieAlgebra →ₗ⁅ℂ⁆ H) = Kₘ := by
  let S := (D.complexArchimedeanCentralizerLie C).map (φ : D.complexLieAlgebra →ₗ⁅ℂ⁆ H)
  apply le_antisymm
  · have h : D.complexArchimedeanCentralizerLie C ≤ (Kₘ).comap (φ : D.complexLieAlgebra →ₗ⁅ℂ⁆ H) := by
      rw [complexArchimedeanCentralizerLie, LieSubalgebra.lieSpan_le]
      rintro _ ⟨X, rfl⟩
      exact (complexLieChartEquiv_one_tmul_mem_harrisKAlgebra D C X.1).mpr X.2
    rintro - ⟨x, hx, rfl⟩
    exact h hx
  · have hreal (z : H) (hz : z ∈ Kₘ) (hr : z ∈ harrisRealForm n I d) : z ∈ S := by
      rw [← D.complexLieChartEquiv_image_realForm C] at hr
      obtain ⟨_, ⟨X, rfl⟩, rfl⟩ := hr
      have hX := (complexLieChartEquiv_one_tmul_mem_harrisKAlgebra D C X).mp hz
      exact ⟨_, LieSubalgebra.subset_lieSpan ⟨⟨X, hX⟩, rfl⟩, rfl⟩
    intro x hx
    let s := harrisLieConjugation n I d
    have hs : s x ∈ Kₘ := harrisLieConjugation_mem_kAlgebra D C hx
    have hi : s (s x) = x := harrisLieConjugation_involutive x
    have ha : x + s x ∈ S := by
      refine hreal _ ((Kₘ).add_mem hx hs) ?_
      rw [harrisRealForm_iff_conjugation_eq]
      change s (x + s x) = _
      rw [map_add, hi, add_comm]
    have hb : Complex.I • (x - s x) ∈ S := by
      refine hreal _ ((Kₘ).smul_mem Complex.I ((Kₘ).sub_mem hx hs)) ?_
      rw [harrisRealForm_iff_conjugation_eq]
      change s (Complex.I • (x - s x)) = _
      rw [map_smulₛₗ, map_sub, hi]
      rw [show starRingEnd ℂ Complex.I = -Complex.I from Complex.conj_I, neg_smul,
        ← smul_neg, neg_sub]
    have hc : -Complex.I / 2 * Complex.I = 1 / 2 := by
      rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg]
    have he : x = (1 / 2 : ℂ) • (x + s x) +
        (-Complex.I / 2) • (Complex.I • (x - s x)) := by
      rw [smul_smul, hc, ← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul]
      norm_num
    rw [he]
    exact S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)

omit [IsScalarTower E F A] in
private theorem lieMultiplier_realAdjoint (g : G) (X : D.realLieAlgebra) :
    ν (D.realAdjoint g X) = ν X := by
  apply (τ).lieMultiplier_eq D.injective_algebraMap_real
  change (g.1.1 : B) * (X : B) * (g.1.1⁻¹ : (B)ˣ) +
    τ ((g.1.1 : B) * (X : B) * (g.1.1⁻¹ : (B)ˣ)) = _
  rw [AlgebraInvolution.apply_conj_of_mem_similitudes, ← add_mul, ← mul_add,
    (τ).add_apply_eq_lieMultiplier D.injective_algebraMap_real,
    ← Algebra.commutes (ν X), mul_assoc, Units.mul_inv, mul_one]

/-- The chart intertwines the adjoint actions of the real similitude group
on the two complex Lie algebras. -/
theorem complexLieChartEquiv_complexAdjoint (g : G) (x : D.complexLieAlgebra) :
    φ (D.complexAdjoint g x) = harrisAd n I d (chart g) (φ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z X =>
    rw [complexAdjoint_tmul, complexLieChartEquiv_tmul, complexLieChartEquiv_tmul, map_smul]
    congr 1
    apply HarrisLieAlgebra.ext
    · rw [HarrisLieAlgebra.factor_mk, lieMultiplier_realAdjoint, harrisAd_apply]
      change (ν X : ℂ) = 1 * (ν X : ℂ) * 1
      rw [one_mul, mul_one]
    · rw [HarrisLieAlgebra.matrices_mk, matrices_harrisAd, HarrisLieAlgebra.matrices_mk]
      have hm : ∀ a b c : B, e (a * b * c) = e a * e b * e c := fun a b c => by
        rw [map_mul, map_mul]
      change e ((g.1.1 : B) * (X : B) * ((g.1.1⁻¹ : Bˣ) : B)) =
        e (g.1.1 : B) * e (X : B) * e ((g.1.1⁻¹ : Bˣ) : B)
      exact hm _ _ _

/-- The adjoint equivariance for the actual archimedean stabilizer and its
Harris matrix stabilizer. -/
theorem complexLieChartEquiv_archimedeanAdjoint (k : D.archimedeanCentralizer C)
    (x : D.complexLieAlgebra) :
    φ ((D.archimedeanPair C).ad k x) = (harrisPair n I d).ad (κ k) (φ x) :=
  D.complexLieChartEquiv_complexAdjoint C k.1 x

end Langlands.Shimura.CentralSimpleUnitaryData
