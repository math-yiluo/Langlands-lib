import Langlands.Shimura.PEL.HarrisCoefficientPrimeValuation
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdicRepresentation
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Pi
import Mathlib.RingTheory.LocalIso

/-! # Localization and flatness of the Harris coefficient fields -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology
open Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients

variable (K : Type) [Field K] [NumberField K] (p : Langlands.Global.FinitePlace ℚ)

/-- Inverting the coefficient prime in the local integers gives the completed field. -/
theorem coefficientIntegers_isLocalizationAway_prime (l : FinitePlacesAbove K p) :
    IsLocalization.Away (harrisCoefficientPrime p : CoefficientIntegers l.1)
      (FiniteCompletion K l.1) := by
  let ℓ := harrisCoefficientPrime p
  let O := CoefficientIntegers l.1
  let B := FiniteCompletion K l.1
  have hℓ : (ℓ : B) ≠ 0 := harrisCoefficientPrime_ne_zero_completion p l
  apply (isLocalization_iff (Submonoid.powers (ℓ : O)) B).2
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, ⟨n, rfl⟩⟩
    rw [isUnit_iff_ne_zero, map_pow, map_natCast]
    exact pow_ne_zero _ hℓ
  · intro z
    have hO : IsOpen (l.1.adicCompletionIntegers K : Set B) := Valued.isOpen_valuationSubring B
    have hzero : (0 : B) ∈ l.1.adicCompletionIntegers K := (l.1.adicCompletionIntegers K).zero_mem
    have hpow : Tendsto (fun j : ℕ => (ℓ : B) ^ j) atTop (𝓝 0) :=
      Valued.tendsto_zero_pow_of_v_lt_one (harrisCoefficientPrime_valued_lt_one p l)
    have hz : Tendsto (fun j : ℕ => z * (ℓ : B) ^ j) atTop (𝓝 0) := by
      simpa only [mul_zero] using hpow.const_mul z
    obtain ⟨n, ha⟩ := (hz.eventually (hO.mem_nhds hzero)).exists
    refine ⟨⟨⟨z * (ℓ : B) ^ n, ha⟩, ⟨(ℓ : O) ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    change z * algebraMap O B ((ℓ : O) ^ n) = z * (ℓ : B) ^ n
    rw [map_pow, map_natCast]
  · intro a b hab
    have e : a = b := FaithfulSMul.algebraMap_injective O B hab
    exact ⟨1, by rw [e]⟩

/-- The product of completed fields is the coefficient ring with the coefficient prime inverted. -/
theorem harrisCoefficientFields_isLocalizationAway_prime :
    IsLocalization.Away (harrisCoefficientPrime p : HarrisCoefficientIntegers K p)
      (HarrisCoefficientFields K p) := by
  let M := Submonoid.powers (harrisCoefficientPrime p : HarrisCoefficientIntegers K p)
  change IsLocalization M (HarrisCoefficientFields K p)
  apply (IsLocalization.iff_map_piEvalRingHom
    (fun l : FinitePlacesAbove K p => CoefficientIntegers l.1) (HarrisCoefficientFields K p) M).mpr
  have (l : FinitePlacesAbove K p) : IsLocalization
      (M.map (Pi.evalRingHom (fun l' : FinitePlacesAbove K p => CoefficientIntegers l'.1) l))
      (FiniteCompletion K l.1) := by
    dsimp only [M]
    rw [Submonoid.map_powers, map_natCast]
    exact coefficientIntegers_isLocalizationAway_prime K p l
  infer_instance

section Component

variable (l : FinitePlacesAbove K p)

local notation "R" => HarrisCoefficientIntegers K p
local notation "B" => FiniteCompletion K (Subtype.val l)
local notation "ℓ" => harrisCoefficientPrime p
local instance : Algebra R B := harrisCoefficientComponentAlgebra K p l

/-- The product-ring element supported at `l` with value the coefficient prime. -/
def harrisCoefficientComponentPrime : R := by
  classical
  exact Pi.single l (ℓ : CoefficientIntegers l.1)

local notation "d" => harrisCoefficientComponentPrime K p l

/-- The supported prime is zero away from its coefficient place. -/
theorem harrisCoefficientComponentPrime_apply_ne {j : FinitePlacesAbove K p} (hj : j ≠ l) :
    d j = 0 := by
  classical
  simp [harrisCoefficientComponentPrime, Pi.single_eq_of_ne hj]

/-- The product-ring element supported at `l` with value `ℓ` maps to the coefficient prime. -/
theorem harrisCoefficientComponent_algebraMap_singlePrime :
    algebraMap R B d = (ℓ : B) := by
  classical
  change harrisCoefficientComponentMap K p l d = _
  rw [harrisCoefficientComponentMap_apply, harrisCoefficientComponentPrime, Pi.single_eq_same, map_natCast]

/-- A single localization at the component prime selects `l` and inverts `ℓ` there. -/
theorem harrisCoefficientComponent_isLocalizationAway :
    IsLocalization.Away d B := by
  classical
  let O := CoefficientIntegers l.1
  have : IsLocalization.Away (ℓ : O) B := coefficientIntegers_isLocalizationAway_prime K p l
  apply (isLocalization_iff (Submonoid.powers d) B).2
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, ⟨n, rfl⟩⟩
    rw [isUnit_iff_ne_zero, map_pow, harrisCoefficientComponent_algebraMap_singlePrime]
    exact pow_ne_zero _ (harrisCoefficientPrime_ne_zero_completion p l)
  · intro z
    obtain ⟨⟨a, ⟨_, ⟨n, rfl⟩⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (ℓ : O)) z
    refine ⟨⟨Pi.single l a, ⟨d ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    change z * algebraMap R B (d ^ n) = harrisCoefficientComponentMap K p l (Pi.single l a)
    rw [map_pow, harrisCoefficientComponent_algebraMap_singlePrime,
      harrisCoefficientComponentMap_apply, Pi.single_eq_same]
    simpa only [map_pow, map_natCast] using h
  · intro a b h
    have hab : a l = b l := FaithfulSMul.algebraMap_injective O B h
    refine ⟨⟨d, ⟨1, pow_one d⟩⟩, ?_⟩
    funext j
    change d j * a j = d j * b j
    by_cases hj : j = l
    · subst j
      rw [hab]
    · simp [harrisCoefficientComponentPrime_apply_ne K p l hj]

end Component

/-- The completed coefficient field at `l` is flat for the algebra map used in the Harris
λ-adic cohomology. -/
theorem harrisCoefficientComponent_flat (l : FinitePlacesAbove K p) :
    letI := harrisCoefficientComponentAlgebra K p l
    Module.Flat (HarrisCoefficientIntegers K p) (FiniteCompletion K l.1) := by
  classical
  let R := HarrisCoefficientIntegers K p
  let B := FiniteCompletion K l.1
  letI : Algebra R B := harrisCoefficientComponentAlgebra K p l
  let d : R := harrisCoefficientComponentPrime K p l
  have : IsLocalization.Away d B := harrisCoefficientComponent_isLocalizationAway K p l
  exact IsLocalization.flat B (Submonoid.powers d)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
