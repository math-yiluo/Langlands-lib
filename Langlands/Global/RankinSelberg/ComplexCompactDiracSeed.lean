import Langlands.Global.RankinSelberg.ComplexCompactDiracCorner
import Langlands.Representation.Archimedean.ComplexPrincipalSeriesExtension
import Langlands.Representation.Archimedean.UnitaryConvolutionDegree

/-! # A compact-finite seed for complex principal-series Dirac estimates -/

noncomputable section

open Finset Matrix
open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open ComplexPrincipalSeriesExtension UnitaryFinitePolynomial
open RealCompactDirac (tail)

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ

/-- The product of corner norms. A large power suppresses the boundary of the upper–lower cell. -/
def cornerProduct (X : Mat) : ℝ := ∏ l : Fin n, ‖corner X l‖

theorem cornerProduct_nonneg (X : Mat) : 0 ≤ cornerProduct X :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

theorem cornerProduct_le_one (k : U) : cornerProduct k.val ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => norm_corner_le_one k l

theorem cornerProduct_le_corner (k : U) (l : ℕ) : cornerProduct k.val ≤ ‖corner k.val l‖ := by
  by_cases hl : l < n
  · let i : Fin n := ⟨l, hl⟩
    rw [cornerProduct, ← Finset.mul_prod_erase Finset.univ (fun j : Fin n => ‖corner k.val j‖)
      (Finset.mem_univ i)]
    have hprod : ∏ j ∈ Finset.univ.erase i, ‖corner k.val j‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => norm_corner_le_one k j
    exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (mul_one _)
  · rw [corner_of_le _ (not_lt.mp hl), norm_one]
    exact cornerProduct_le_one k

theorem cornerProduct_one : cornerProduct (1 : Mat) = 1 := by
  simp [cornerProduct, corner_one]

theorem continuous_cornerProduct : Continuous (cornerProduct (n := n)) :=
  continuous_finsetProd _ fun l _ => (continuous_corner l).norm

/-- The polynomial carrying the inducing character on the diagonal phases. -/
def angularPolynomial (ds : List ComplexCharacterData) (X : Mat) : ℂ :=
  ∏ l : Fin n, corner X l ^ (nzWeight ds l).toNat * conj (corner X l) ^ (-nzWeight ds l).toNat

theorem angularPolynomial_eq_nzFunction (ds : List ComplexCharacterData) (k : U) :
    angularPolynomial ds k.val = nzFunction n ds k.val := by
  have hGram (l : ℕ) : lowGram l k.val = 1 := by
    simpa only [one_mul, lowGram_one] using lowGram_mul_unitary l (1 : Mat) k.prop
  simp [angularPolynomial, nzFunction, nzFactor, minorFactor, corner_eq_lowMinor, hGram]

theorem angularPolynomial_one (ds : List ComplexCharacterData) : angularPolynomial ds (1 : Mat) = 1 := by
  simp [angularPolynomial, corner_one]

theorem angularPolynomial_diagonal_mul (ds : List ComplexCharacterData) (a : Fin n → ℂ) (X : Mat) :
    angularPolynomial ds (Matrix.diagonal a * X) =
      angularPolynomial ds (Matrix.diagonal a) * angularPolynomial ds X := by
  rw [angularPolynomial, angularPolynomial, angularPolynomial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hd : (Matrix.diagonal a).IsUpperTriangular := fun _ _ hij => Matrix.diagonal_apply_ne _ hij.ne'
  have hc : corner (Matrix.diagonal a) l = ∏ i ∈ tail n l, a i := by
    simpa only [mul_one, Matrix.diagonal_apply_eq, corner_one] using
      corner_upper_mul hd (1 : Mat) l
  rw [corner_upper_mul hd, hc]
  simp only [Matrix.diagonal_apply_eq, mul_pow, map_mul]
  ring

/-- The normalized principal-series character evaluated on diagonal phases. -/
def phaseCharacter (ds : List ComplexCharacterData) (a : Fin n → ℂˣ) : ℂ :=
  principalSeriesCharacter ℂ n (complexPositionCharacter ds) (fun i => ComplexGramFormula.phaseUnit (a i))

theorem norm_phaseCharacter (ds : List ComplexCharacterData) (a : Fin n → ℂˣ) :
    ‖phaseCharacter ds a‖ = 1 := by
  rw [phaseCharacter, Langlands.Archimedean.principalSeriesCharacter_eq, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [unitChar, ComplexGramFormula.norm_phaseUnit]

theorem angularPolynomial_phaseMatrix (ds : List ComplexCharacterData) (a : Fin n → ℂˣ) :
    angularPolynomial ds (phaseMatrix a).val = phaseCharacter ds a := by
  rw [angularPolynomial_eq_nzFunction, phaseMatrix_val, phaseCharacter,
    Langlands.Archimedean.principalSeriesCharacter_eq]
  have hb : (Matrix.diagonal (fun i => (ComplexGramFormula.phaseUnit (a i) : ℂ))).IsUpperTriangular :=
    fun _ _ hij => Matrix.diagonal_apply_ne _ hij.ne'
  have hd (i : Fin n) : Matrix.diagonal (fun j => (ComplexGramFormula.phaseUnit (a j) : ℂ)) i i ≠ 0 := by
    rw [Matrix.diagonal_apply_eq]
    exact (ComplexGramFormula.phaseUnit (a i)).ne_zero
  have h₁ : nzFunction n ds (1 : Mat) = 1 :=
    (angularPolynomial_eq_nzFunction ds (1 : U)).symm.trans (angularPolynomial_one ds)
  simpa only [h₁, mul_one, Matrix.diagonal_apply_eq, nzFullExponent] using
    nzFunction_mul_of_isUpperTriangular ds hb hd (isUnit_one : IsUnit (1 : Mat))

theorem cornerProduct_phaseMatrix_mul (a : Fin n → ℂˣ) (X : Mat) :
    cornerProduct ((phaseMatrix a).val * X) = cornerProduct X := by
  rw [cornerProduct, cornerProduct]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hb : (Matrix.diagonal (fun i => (ComplexGramFormula.phaseUnit (a i) : ℂ))).IsUpperTriangular :=
    fun _ _ hij => Matrix.diagonal_apply_ne _ hij.ne'
  rw [phaseMatrix_val, corner_upper_mul hb, norm_mul, norm_prod]
  simp [ComplexGramFormula.norm_phaseUnit]

/-- The seed profile before extension from the compact group. -/
def seedProfile (ds : List ComplexCharacterData) (m : ℕ) (k : U) : ℂ :=
  angularPolynomial ds k.val * (cornerProduct k.val ^ (2 * m) : ℝ)

theorem seedProfile_phaseMatrix_mul (ds : List ComplexCharacterData) (m : ℕ)
    (a : Fin n → ℂˣ) (k : U) :
    seedProfile ds m (phaseMatrix a * k) = phaseCharacter ds a * seedProfile ds m k := by
  have hang : angularPolynomial ds ((phaseMatrix a).val * k.val) =
      phaseCharacter ds a * angularPolynomial ds k.val := by
    simpa only [← phaseMatrix_val, angularPolynomial_phaseMatrix] using
      angularPolynomial_diagonal_mul ds (fun i => (ComplexGramFormula.phaseUnit (a i) : ℂ)) k.val
  simp only [seedProfile, Submonoid.coe_mul, hang, cornerProduct_phaseMatrix_mul, mul_assoc]

private theorem polynomial_corner (l : ℕ) (h : ℂ →+* ℂ)
    (hh : ∀ i j : Fin n, (fun k : U => h (k.val i j)) ∈ polynomialFunctions n) :
    (fun k : U => h (corner k.val l)) ∈ polynomialFunctions n := by
  let M : Matrix (LowIdx n l) (LowIdx n l) (U → ℂ) := Matrix.of fun i j k => h (k.val i j)
  have hM : M.det ∈ polynomialFunctions n :=
    det_mem_subalgebra (polynomialFunctions n) M fun i j => hh i j
  have hfun : M.det = fun k : U => h (corner k.val l) := by
    funext k
    let ev := Pi.evalRingHom (fun _ : U => ℂ) k
    change ev M.det = _
    rw [RingHom.map_det, corner_eq_lowMinor, lowMinor, RingHom.map_det]
    rfl
  rwa [hfun] at hM

theorem seedProfile_mem_polynomialFunctions (ds : List ComplexCharacterData) (m : ℕ) :
    seedProfile (n := n) ds m ∈ polynomialFunctions n := by
  let S := polynomialFunctions n
  have hcorner (l : ℕ) : (fun k : U => corner k.val l) ∈ S :=
    polynomial_corner l (RingHom.id ℂ) fun i j => coord_mem_polynomialFunctions (Sum.inl (i, j))
  have hconj (l : ℕ) : (fun k : U => conj (corner k.val l)) ∈ S :=
    polynomial_corner l (starRingEnd ℂ) fun i j => coord_mem_polynomialFunctions (Sum.inr (i, j))
  have hang : (fun k : U => angularPolynomial ds k.val) ∈ S := by
    have H := prod_mem (S := S) (t := (Finset.univ : Finset (Fin n))) fun l _ =>
      S.mul_mem (S.pow_mem (hcorner l) (nzWeight ds l).toNat)
        (S.pow_mem (hconj l) (-nzWeight ds l).toNat)
    convert H using 1
    funext k
    simp only [angularPolynomial, Finset.prod_apply, Pi.mul_apply, Pi.pow_apply]
  have hrad : (fun k : U => (cornerProduct k.val ^ (2 * m) : ℝ) : U → ℂ) ∈ S := by
    have H := S.pow_mem
      (prod_mem (S := S) (t := (Finset.univ : Finset (Fin n))) fun l _ =>
        S.mul_mem (hcorner l) (hconj l)) m
    have hfun (k : U) : (∏ l : Fin n, corner k.val l * conj (corner k.val l)) =
        (cornerProduct k.val ^ 2 : ℝ) := by
      rw [cornerProduct, ← Finset.prod_pow, Complex.ofReal_prod]
      simp only [Complex.mul_conj', Complex.ofReal_pow]
    convert H using 1
    funext k
    simp only [Finset.prod_apply, Pi.mul_apply, Pi.pow_apply, hfun, ← Complex.ofReal_pow, pow_mul]
  exact S.mul_mem hang hrad

theorem continuous_seedProfile (ds : List ComplexCharacterData) (m : ℕ) :
    Continuous (seedProfile (n := n) ds m) := by
  unfold seedProfile angularPolynomial
  have hcorner (l : ℕ) : Continuous (fun k : U => corner k.val l) :=
    (continuous_corner l).comp continuous_subtype_val
  refine Continuous.mul (continuous_finsetProd _ fun l _ => ?_)
    (Complex.continuous_ofReal.comp ((continuous_cornerProduct.comp continuous_subtype_val).pow _))
  exact ((hcorner l).pow _).mul ((continuous_star.comp (hcorner l)).pow _)

/-- Extend the compact seed in the inducing principal series. -/
def seedVector (ds : List ComplexCharacterData) (m : ℕ) : Langlands.GeneralLinear n ℂ → ℂ :=
  extension (GramFormula.shiftedExponent n (ComplexGramFormula.complexPositionExponent ds))
    (seedProfile ds m)

theorem seedVector_mem (ds : List ComplexCharacterData) (m : ℕ) :
    seedVector (n := n) ds m ∈ kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n) := by
  obtain ⟨N, hN⟩ := exists_mem_degreeLE (seedProfile_mem_polynomialFunctions (n := n) ds m)
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : U =>
      fun x => seedProfile ds m (x * k))) :=
    Submodule.finiteDimensional_of_le (show Submodule.span ℂ (Set.range fun k : U =>
        fun x => seedProfile ds m (x * k)) ≤ degreeLE n N from
      Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact right_mem_degreeLE hN k))
  exact extension_mem_kFiniteFunctions _ (ComplexGramFormula.complexPositionCharacter_eq_phaseUnit_mul ds)
    (continuous_seedProfile ds m) hfin (seedProfile_phaseMatrix_mul ds m)

theorem seedVector_unitary (ds : List ComplexCharacterData) (m : ℕ) (k : U) :
    seedVector ds m (Unitary.toUnits k) = seedProfile ds m k := extension_unitary _ _ _

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
