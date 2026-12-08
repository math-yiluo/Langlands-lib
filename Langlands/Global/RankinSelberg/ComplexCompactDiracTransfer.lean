import Langlands.Global.RankinSelberg.ComplexGodementCompactPairing
import Langlands.Global.RankinSelberg.ComplexCompactDiracSeed
import Langlands.Representation.Archimedean.ComplexKIntegralInvariance

/-! # Transfer of right translation in the compact pairing -/

noncomputable section

open Matrix MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.Operator
open scoped Langlands.Archimedean.ComplexDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open ComplexGramFormula (phaseUnit norm_phaseUnit complexPositionExponent
  complexPositionCharacter_eq_phaseUnit_mul)
open ComplexPrincipalSeriesExtension (extension extension_mul_left extension_unitary
  contMDiff_extension phaseMatrix)
open ComplexKIntegralInvariance (modulusCharacter)

variable {n : ℕ}
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "G" => Langlands.GeneralLinear n ℂ
local notation "K" => unitaryCompact ℂ n

scoped instance unitaryMatrixMeasurableSpace (n : ℕ) :
    MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ) := borel _

scoped instance unitaryMatrixBorelSpace (n : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Fin n) ℂ) := ⟨rfl⟩

private def unitaryEquiv (n : ℕ) : Matrix.unitaryGroup (Fin n) ℂ ≃ₜ* unitaryCompact ℂ n where
  toFun k := ⟨Unitary.toUnits k, k.2⟩
  invFun k := ⟨((k : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ), k.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' k l := Subtype.ext (Unitary.toUnits.map_mul k l)
  continuous_toFun := continuous_unitary_toUnits.subtype_mk _
  continuous_invFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _

private theorem map_haarUnitary (n : ℕ) :
    (Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n).map (unitaryEquiv n) = ComplexDuality.unitaryHaar n := by
  have : ((Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n).map (unitaryEquiv n)).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure _ (unitaryEquiv n).toMonoidHom
      (unitaryEquiv n).continuous (unitaryEquiv n).surjective
  have : IsProbabilityMeasure ((Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n).map (unitaryEquiv n)) :=
    inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

private theorem integral_unitaryCompact (F : G → ℂ) :
    (∫ k : K, F (k : G) ∂ComplexDuality.unitaryHaar n) =
      ∫ k : U, F (Unitary.toUnits k) ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n := by
  rw [← map_haarUnitary]
  exact integral_map_equiv (μ := Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n)
    (unitaryEquiv n).toHomeomorph.toMeasurableEquiv (fun k : K => F k)

/-! ## Dual extension -/

/-- The exponent in the normalized extension of an inverse-phase-covariant profile. -/
def dualExponent (n : ℕ) (ds : List ComplexCharacterData) : Fin n → ℂ :=
  GramFormula.shiftedExponent n (fun l => -complexPositionExponent ds l)

/-- The inducing character whose normalized series pairs with the standard module. -/
def dualPositionCharacter (ds : List ComplexCharacterData) (l : ℕ) (z : ℂˣ) : ℂ :=
  (complexPositionCharacter ds l z)⁻¹

private theorem complexPositionCharacter_ne_zero :
    ∀ (ds : List ComplexCharacterData) (l : ℕ) (z : ℂˣ),
      complexPositionCharacter ds l z ≠ 0
  | [], _, _ => one_ne_zero
  | d :: _, 0, z => (d.character z).ne_zero
  | _ :: ds, l + 1, z => complexPositionCharacter_ne_zero ds l z

private theorem dualPositionCharacter_factor (ds : List ComplexCharacterData) (l : ℕ) (z : ℂˣ) :
    dualPositionCharacter ds l z = dualPositionCharacter ds l (phaseUnit z) *
      ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (-complexPositionExponent ds l) := by
  rw [dualPositionCharacter, complexPositionCharacter_eq_phaseUnit_mul ds l z, mul_inv,
    Complex.cpow_neg, dualPositionCharacter]

private theorem dualPhaseCharacter_eq (ds : List ComplexCharacterData) (a : Fin n → ℂˣ) :
    principalSeriesCharacter ℂ n (dualPositionCharacter ds) (fun i => phaseUnit (a i)) =
      (phaseCharacter ds a)⁻¹ := by
  simp [principalSeriesCharacter, phaseCharacter, dualPositionCharacter, norm_phaseUnit,
    Finset.prod_inv_distrib]

/-- The product of the two normalized inducing factors is the Borel modulus. -/
theorem principalSeriesCharacter_mul_dual (ds : List ComplexCharacterData) (a : Fin n → ℂˣ) :
    principalSeriesCharacter ℂ n (complexPositionCharacter ds) a *
        principalSeriesCharacter ℂ n (dualPositionCharacter ds) a =
      principalSeriesCharacter ℂ n (modulusCharacter n) a := by
  simp only [principalSeriesCharacter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [dualPositionCharacter, modulusCharacter, Complex.finrank_real_complex]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (complexPositionCharacter_ne_zero ds i (a i)), one_mul]

/-- Inverse covariance under left multiplication by the diagonal unitary subgroup. -/
def IsInversePhaseCovariant (ds : List ComplexCharacterData) (ψ : U → ℂ) : Prop :=
  ∀ (a : Fin n → ℂˣ) (k : U), ψ (phaseMatrix a * k) = (phaseCharacter ds a)⁻¹ * ψ k

theorem dualExtension_mul_left {ds : List ComplexCharacterData} {ψ : U → ℂ}
    (hψ : IsInversePhaseCovariant ds ψ) (a : Fin n → ℂˣ) (u : upperUnipotent n ℂ) (g : G) :
    extension (dualExponent n ds) ψ ((Iwasawa.diagonalUnits a : G) * (u : G) * g) =
      principalSeriesCharacter ℂ n (dualPositionCharacter ds) a *
        extension (dualExponent n ds) ψ g :=
  extension_mul_left _ (dualPositionCharacter_factor ds)
    (fun b k => (hψ b k).trans (by rw [dualPhaseCharacter_eq])) a u g

/-- A polynomial inverse-phase-covariant profile extends to a smooth dual vector. -/
theorem dualExtension_mem_principalSeries {ds : List ComplexCharacterData} {ψ : U → ℂ}
    (hpoly : ψ ∈ UnitaryFinitePolynomial.polynomialFunctions n)
    (hψ : IsInversePhaseCovariant ds ψ) :
    extension (dualExponent n ds) ψ ∈ principalSeries ℂ n (dualPositionCharacter ds) := by
  obtain ⟨P, hP⟩ := UnitaryFinitePolynomial.exists_mvPolynomial_of_mem_polynomialFunctions hpoly
  exact ⟨contMDiff_extension _ hP, dualExtension_mul_left hψ⟩

/-- Right translation on a standard vector transfers to inverse right translation on the
dual test vector in the compact bilinear pairing. -/
theorem integral_translate_eq {ds : List ComplexCharacterData} {f : G → ℂ} {ψ : U → ℂ}
    (hf : f ∈ complexStandardModule n ds)
    (hpoly : ψ ∈ UnitaryFinitePolynomial.polynomialFunctions n)
    (hψ : IsInversePhaseCovariant ds ψ) (g : G) :
    (∫ k : U, f (Unitary.toUnits k * g) * ψ k ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n) =
      ∫ k : U, f (Unitary.toUnits k) * extension (dualExponent n ds) ψ
        (Unitary.toUnits k * g⁻¹) ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n := by
  let F : G → ℂ := fun x => f x * extension (dualExponent n ds) ψ (x * g⁻¹)
  have hd := rightTranslation_mem_principalSeries (dualPositionCharacter ds)
    (dualExtension_mem_principalSeries hpoly hψ) g⁻¹
  have hF : F ∈ principalSeries ℂ n (modulusCharacter n) := by
    refine ⟨(contDiff_mul : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2)).contMDiff.comp
      (hf.1.prodMk_space hd.1), fun a u x => ?_⟩
    change f (_ * _ * x) * Whittaker.rightTranslation ℂ G g⁻¹
      (extension (dualExponent n ds) ψ) (_ * _ * x) = _
    rw [hf.2, hd.2]
    dsimp [F, Whittaker.rightTranslation]
    rw [← principalSeriesCharacter_mul_dual ds a]
    ring
  have h := ComplexKIntegralInvariance.integral_mul_eq hF g
  change (∫ k : K, (fun x : G => F (x * g)) k ∂ComplexDuality.unitaryHaar n) =
    ∫ k : K, F k ∂ComplexDuality.unitaryHaar n at h
  rw [integral_unitaryCompact (fun x => F (x * g)), integral_unitaryCompact F] at h
  simpa only [F, mul_assoc, mul_inv_cancel, mul_one, extension_unitary] using h

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
