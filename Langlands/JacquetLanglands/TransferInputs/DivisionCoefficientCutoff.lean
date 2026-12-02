import Langlands.JacquetLanglands.RegularDivisionParameters
import Langlands.HarmonicAnalysis.Distribution.Haar
import Langlands.JacquetLanglands.DivisionMatching
import Langlands.JacquetLanglands.DivisionUnits

/-! # Common polynomial cutoffs for division orbital transfer -/

noncomputable section

universe u

namespace Langlands.JacquetLanglands

open Langlands.BaseChange.SigmaLiftCharacterIdentity (coefficients coefficients_conj
  continuous_coefficients)
open Langlands.BaseChange (IsEllipticSupported)
open Langlands.CentralSimple
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.HarmonicAnalysis.Distribution (multiplyTest)
open Langlands.TraceFormula (orbitalIntegral twistedOrbitalIntegral twistedOrbitFunction
  twistedOrbitFunction_mk twistedCentralizer)
open MeasureTheory

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable (F D : Type u) [Field F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D]

/-- Coefficients of the reduced characteristic polynomial below degree `n`. -/
def divisionCoefficientsBelow (n : ℕ) (g : Dˣ) : Fin n → F :=
  fun i => (reducedCharpoly F D (g : D)).coeff i

/-- Reduced coefficients, like ordinary coefficients, are conjugacy invariant. -/
theorem divisionCoefficientsBelow_conj {n : ℕ} (x g : Dˣ) :
    divisionCoefficientsBelow F D n (x⁻¹ * g * x) = divisionCoefficientsBelow F D n g := by
  funext i
  simp only [divisionCoefficientsBelow, reducedCharpoly_unit_conj]

/-- The coefficient vector at the reduced degree is continuous. -/
theorem continuous_divisionCoefficientsBelow [TopologicalSpace F] [IsTopologicalRing F]
    [TopologicalSpace D] [IsModuleTopology F D] {n : ℕ} (hd : reducedDegree F D = n) :
    Continuous (divisionCoefficientsBelow F D n) := by
  subst n
  exact continuous_divisionCoefficients F D

variable {F D}

/-- Corresponding elements have the same coefficient vector. -/
theorem Corresponds.coefficients_eq {n : ℕ} {g : GeneralLinear n F} {g' : Dˣ}
    (h : Corresponds F D g g') : coefficients g = divisionCoefficientsBelow F D n g' := by
  funext i
  exact congrArg (fun p : _root_.Polynomial F => p.coeff i) h.2.2

/-- For the same degree, the common coefficient vector determines the whole polynomial. -/
theorem charpoly_eq_reducedCharpoly_of_coefficients_eq {n : ℕ}
    {g : GeneralLinear n F} {g' : Dˣ} (hd : reducedDegree F D = n)
    (he : coefficients g = divisionCoefficientsBelow F D n g') :
    g.val.charpoly = reducedCharpoly F D (g' : D) := by
  subst n
  change coefficients g = divisionCoefficients F D g' at he
  rw [← BaseChange.polynomialOfCoefficients_coefficients g, he,
    polynomialOfCoefficients_divisionCoefficients]

section OrbitalIntegral

private theorem orbitalIntegral_mul_of_conjugacyInvariant {G : Type*} [Group G]
    [TopologicalSpace G] (g : G) (ν : Measure (Langlands.QuotientIntegration.LeftQuotient
      (twistedCentralizer (MonoidHom.id G) g))) (c f : G → ℂ)
    (hc : ∀ x, c (x⁻¹ * g * x) = c g) :
    orbitalIntegral g ν (fun x => c x * f x) = c g * orbitalIntegral g ν f := by
  have he : twistedOrbitFunction (MonoidHom.id G) g (fun x => c x * f x) =
      fun q => c g * twistedOrbitFunction (MonoidHom.id G) g f q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => simp only [twistedOrbitFunction_mk, MonoidHom.id_apply, hc]
  simp only [twistedOrbitalIntegral, he, integral_const_mul]

variable [TopologicalSpace F] [IsTopologicalRing F]
  [TopologicalSpace D] [IsTopologicalRing D] {n : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace Dˣ] [BorelSpace Dˣ]

/-- A common clopen coefficient cutoff preserves matching. If the division test is
already supported in the window, only the split test needs to be multiplied. -/
theorem AreMatching.restrict_coefficients {μ : Measure (GeneralLinear n F)}
    {μ' : Measure Dˣ} {f : SchwartzBruhat (GeneralLinear n F)} {f' : SchwartzBruhat Dˣ}
    (he : IsEllipticSupported (f : GeneralLinear n F → ℂ))
    (hm : AreMatching μ μ' (f : GeneralLinear n F → ℂ) (f' : Dˣ → ℂ))
    {C : Set (Fin n → F)} (hC : IsClopen C)
    (hf' : Function.support f' ⊆ divisionCoefficientsBelow F D n ⁻¹' C) :
    let c := LocallyConstant.charFn ℂ (hC.preimage continuous_coefficients)
    IsEllipticSupported (multiplyTest c f : GeneralLinear n F → ℂ) ∧
      AreMatching μ μ' (multiplyTest c f : GeneralLinear n F → ℂ) (f' : Dˣ → ℂ) := by
  classical
  let c := LocallyConstant.charFn ℂ (hC.preimage
    (continuous_coefficients (R := F) (n := n)))
  let c' := (divisionCoefficientsBelow F D n ⁻¹' C).indicator (fun _ => (1 : ℂ))
  have he' : IsEllipticSupported (multiplyTest c f : GeneralLinear n F → ℂ) :=
    fun g hg => he g (right_ne_zero_of_mul hg)
  refine ⟨he', (areMatching_iff_of_isEllipticSupported he').2 ?_⟩
  intro g g' hgg' μg _ _ μg' _ _ ν ν' hν hν' hassoc
  have hsplit (x : GeneralLinear n F) : c (x⁻¹ * g * x) = c g := by
    simp only [c, LocallyConstant.coe_charFn, Set.indicator, Set.mem_preimage,
      Pi.one_apply, coefficients_conj]
  have hdivision (x : Dˣ) : c' (x⁻¹ * g' * x) = c' g' := by
    simp only [c', Set.indicator, Set.mem_preimage, divisionCoefficientsBelow_conj]
  have hcc' : c g = c' g' := by
    simp only [c, c', LocallyConstant.coe_charFn, Set.indicator, Set.mem_preimage,
      Pi.one_apply, hgg'.coefficients_eq]
  have hfix : (fun x => c' x * f' x) = (f' : Dˣ → ℂ) := by
    funext x
    by_cases hx : f' x = 0
    · simp only [hx, mul_zero]
    · change (divisionCoefficientsBelow F D n ⁻¹' C).indicator (fun _ => (1 : ℂ)) x *
        f' x = f' x
      rw [Set.indicator_of_mem (hf' hx), one_mul]
  change orbitalIntegral g ν (fun x => c x * f x) = orbitalIntegral g' ν' f'
  calc
    _ = c g * orbitalIntegral g ν f :=
      orbitalIntegral_mul_of_conjugacyInvariant g ν c f hsplit
    _ = c' g' * orbitalIntegral g' ν' f' := by
      rw [hcc', hm.2 g g' hgg' μg μg' ν ν' hν hν' hassoc]
    _ = orbitalIntegral g' ν' f' := by
      rw [← orbitalIntegral_mul_of_conjugacyInvariant g' ν' c' f' hdivision, hfix]

end OrbitalIntegral

end Langlands.JacquetLanglands
