import Langlands.Covering.KazhdanPatterson.MetaplecticStarMap
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.KTheory.HilbertNormResidueQuadraticProof

/-! # The quadratic part of the Hilbert pairing -/

noncomputable section

namespace Langlands.KazhdanPatterson

open ClassFieldTheory.Local.Artin ClassFieldTheory.Local.KummerNorm
open KTheory LocalClassField Polynomial

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [NeZero (2 : F)] {n : ℕ}

/-- The quadratic Hilbert pairing with its signs viewed as roots of unity of even degree. -/
def kpQuadraticHilbertPairing (he : Even n) : Fˣ →* Fˣ →* rootsOfUnity n F where
  toFun a := (kpSignRootOfUnity he).comp (hilbertSymbol F a)
  map_one' := MonoidHom.ext fun b => by
    change kpSignRootOfUnity he (hilbertSymbol F 1 b) = 1
    rw [hilbertSymbol_one_left, map_one]
  map_mul' a b := MonoidHom.ext fun c => by
    change kpSignRootOfUnity he (hilbertSymbol F (a * b) c) =
      kpSignRootOfUnity he (hilbertSymbol F a c) * kpSignRootOfUnity he (hilbertSymbol F b c)
    rw [hilbertSymbol_mul_left, map_mul]

private theorem hilbertNormResidue_pow_half [NeZero n] (he : Even n)
    (hζ : (primitiveRoots n F).Nonempty) (a b : Fˣ) :
    hilbertNormResidue hζ a b ^ (n / 2) = kpQuadraticHilbertPairing he a b := by
  have hEven := he
  obtain ⟨m, hm⟩ := hEven
  have hchar : ringChar F ≠ 2 := by
    intro hc
    have hcast : ((2 : ℕ) : F) = 0 :=
      (CharP.cast_eq_zero_iff F (ringChar F) 2).2 (by rw [hc])
    exact two_ne_zero hcast
  have hζ₂ : (primitiveRoots 2 F).Nonempty :=
    ⟨-1, (mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one (ringChar F) hchar)⟩
  let E := radicalField F n (b : F)
  let _ : IsAbelianGalois F E := isAbelianGalois_radicalField hζ b
  let β := rootOfSplitsXPowSubC (NeZero.pos n) (b : F) E
  have hβ : β ^ n = algebraMap F E (b : F) := rootOfSplitsXPowSubC_pow (b : F) E
  have hβ₂ : (β ^ m) ^ 2 = algebraMap F E (b : F) := by
    rw [← pow_mul, show m * 2 = n by omega, hβ]
  apply Subtype.ext
  apply Units.ext
  rw [show n / 2 = m by omega]
  change (((hilbertNormResidue hζ a b : Fˣ) : F) ^ m) =
    ((hilbertSymbol F a b : ℤ) : F)
  rw [← hilbertNormResidue_quadratic hζ₂ a b]
  apply (algebraMap F E).injective
  rw [map_pow, hilbertNormResidue_eq_kummerCharacter hζ a hβ, algebraMap_kummerCharacter,
    hilbertNormResidue_eq_kummerCharacter hζ₂ a hβ₂, algebraMap_kummerCharacter, div_pow, map_pow]

/-- Raising an even-degree Hilbert symbol to the half degree gives the quadratic symbol.
The same holds for the inverse convention, since a sign is its own inverse. -/
theorem kpHilbertPairing_pow_half [NeZero n] (he : Even n)
    (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (a b : Fˣ) :
    H a b ^ (n / 2) = kpQuadraticHilbertPairing he a b := by
  rcases hH with rfl | rfl
  · rw [hilbertNormResiduePairing_apply]
    exact hilbertNormResidue_pow_half he hζ a b
  · rw [MonoidHom.inv_apply, MonoidHom.inv_apply, hilbertNormResiduePairing_apply, inv_pow,
      hilbertNormResidue_pow_half he hζ a b]
    change (kpSignRootOfUnity he (hilbertSymbol F a b))⁻¹ =
      kpSignRootOfUnity he (hilbertSymbol F a b)
    apply inv_eq_of_mul_eq_one_left
    rw [← map_mul, hilbertSymbol_mul_self, map_one]

end Langlands.KazhdanPatterson
