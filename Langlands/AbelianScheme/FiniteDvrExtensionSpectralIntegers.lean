import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.Galois.Local.SpectralIntegerExtensions
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-! # The ring of a finite DVR extension as a spectral integer ring -/

noncomputable section

open IsLocalRing Langlands.LocalGalois

namespace Langlands.AbelianScheme.FiniteDvrExtension

set_option autoImplicit false

universe u

variable {K L : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsDiscreteValuationRing (baseIntegers K)]
  [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  (E : FiniteDvrExtension (extensionIntegers K L) L)
  [Algebra K E.fractionField] [IsScalarTower K L E.fractionField]
  [FiniteDimensional K E.fractionField] [Algebra.IsSeparable K E.fractionField]

private abbrev adicIntegers : ValuationSubring E.fractionField :=
  ((IsDiscreteValuationRing.maximalIdeal E.ring).valuation E.fractionField).valuationSubring

private theorem spectralIntegers_eq_adic :
    extensionIntegers K E.fractionField = adicIntegers E := by
  let : Algebra (baseIntegers K) E.ring :=
    ((algebraMap (extensionIntegers K L) E.ring).comp
      (algebraMap (baseIntegers K) (extensionIntegers K L))).toAlgebra
  let : IsScalarTower (baseIntegers K) E.ring E.fractionField :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap (baseIntegers K) E.fractionField a =
        ((algebraMap E.ring E.fractionField).comp
          (algebraMap (extensionIntegers K L) E.ring))
            (algebraMap (baseIntegers K) (extensionIntegers K L) a)
      rw [E.mapsCommute, RingHom.comp_apply,
        ← IsScalarTower.algebraMap_apply (baseIntegers K) (extensionIntegers K L) L,
        IsScalarTower.algebraMap_apply (baseIntegers K) K L,
        ← IsScalarTower.algebraMap_apply K L E.fractionField]
      rfl
  let S := extensionIntegers K E.fractionField
  let T := adicIntegers E
  have hST : S ≤ T := by
    intro x hx
    have h : IsIntegral (baseIntegers K) x :=
      (integral_iff_mem_spectralIntegers K E.fractionField x).mpr hx
    obtain ⟨y, rfl⟩ :=
      IsIntegrallyClosed.algebraMap_eq_of_integral (h.tower_top (A := E.ring))
    exact (IsDiscreteValuationRing.maximalIdeal E.ring).valuation_le_one y
  let P : PrimeSpectrum S := ⟨S.idealOfLE T hST, inferInstance⟩
  have hP : P.asIdeal ≠ ⊥ := by
    intro h
    have he : P = ⟨⊥, inferInstance⟩ := PrimeSpectrum.ext h
    have ht : T = ⊤ := by
      simpa only [P, ValuationSubring.primeSpectrumEquiv_apply, ValuationSubring.ofPrime_idealOfLE,
        ValuationSubring.ofPrime_bot] using congrArg (fun Q => (S.primeSpectrumEquiv Q).1) he
    exact (Valuation.valuationSubring_eq_top_iff _).mp ht inferInstance
  have hm : P = ⟨maximalIdeal S, inferInstance⟩ :=
    PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (P.isPrime.isMaximal hP))
  symm
  simpa [P, ValuationSubring.primeSpectrumEquiv_apply] using
    congrArg (fun Q => (S.primeSpectrumEquiv Q).1) hm

/-- Identify the extending DVR with the spectral integers of its fraction field. -/
def spectralIntegersEquiv : E.ring ≃+* extensionIntegers K E.fractionField :=
  (IsDiscreteValuationRing.equivValuationSubring (A := E.ring) (K := E.fractionField)).trans
    (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
      (spectralIntegers_eq_adic E).symm))

@[simp]
theorem spectralIntegersEquiv_coe (x : E.ring) :
    (spectralIntegersEquiv E x : E.fractionField) = algebraMap E.ring E.fractionField x :=
  rfl

end Langlands.AbelianScheme.FiniteDvrExtension
