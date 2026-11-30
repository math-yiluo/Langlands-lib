import Langlands.KTheory.HilbertNormResidueNormStatement

/-!
# Proof of the norm compatibility of the arithmetic Hilbert symbol

`hilbertNormResidueNorm` proves `HilbertNormResidueNormStatement`: for a finite
separable extension `K'/K` of nonarchimedean local fields containing a primitive
`n`-th root of unity, `(a, b)_{K'} = (N_{K'/K} a, b)_K` for `a ∈ K'ˣ` and `b ∈ Kˣ`
(Serre, *Local Fields* (1979), Chapter XIV, §2, Proposition 6, p. 208, and
Exercise 4, p. 209, with the entries exchanged; `serre-1979-local-fields`).

The radical field of `b` over `K` embeds over `K` into the radical field of `b`
over `K'`. The quotient formula `algebraMap_hilbertNormResidue` computes both
symbols on the same `n`-th root of `b`, and the norm compatibility of the local
Artin map, `restrictNormalHom_arithmeticFiniteArtin_normUnits`, identifies the
two Artin automorphisms on that root.
-/

noncomputable section

namespace Langlands.KTheory

open Polynomial
open Langlands.LocalClassField Langlands.ClassFieldTheory.Local.Artin
  Langlands.ClassFieldTheory.Local.KummerNorm

universe u v

/-- The arithmetic Hilbert symbol is compatible with the norm of a finite
separable extension in its first entry. -/
theorem hilbertNormResidueNorm : HilbertNormResidueNormStatement.{u, v} := by
  intro K K' _ _ _ _ _ _ _ _ _ _ _ _ n _ hζ hζ' a b
  set b' : K'ˣ := Units.map (algebraMap K K').toMonoidHom b with hb'
  let E := radicalField K' n (b' : K')
  let : IsAbelianGalois K' E := isAbelianGalois_radicalField hζ' b'
  let : Algebra K E := ((algebraMap K' E).comp (algebraMap K K')).toAlgebra
  have : IsScalarTower K K' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let R := radicalField K n (b : K)
  let : IsAbelianGalois K R := isAbelianGalois_radicalField hζ b
  have hbE : algebraMap K E (b : K) = algebraMap K' E (b' : K') := by
    rw [IsScalarTower.algebraMap_apply K K' E, hb', Units.coe_map]
    rfl
  have hsplits : ((X ^ n - C (b : K)).map (algebraMap K E)).Splits := by
    obtain ⟨ζ, hprim⟩ := hζ
    have hprimE := ((mem_primitiveRoots (NeZero.pos n)).mp hprim).map_of_injective
      (algebraMap K E).injective
    have hρ : (rootOfSplitsXPowSubC (NeZero.pos n) (b' : K') E) ^ n =
        algebraMap K E (b : K) := by
      rw [hbE]
      exact rootOfSplitsXPowSubC_pow (b' : K') E
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot hprimE hρ
  let ι : R →ₐ[K] E := IsSplittingField.lift R _ hsplits
  let : Algebra R E := ι.toRingHom.toAlgebra
  have : IsScalarTower K R E := IsScalarTower.of_algHom ι
  let β := rootOfSplitsXPowSubC (NeZero.pos n) (b : K) R
  have hβ : β ^ n = algebraMap K R (b : K) := rootOfSplitsXPowSubC_pow (b : K) R
  have hβE : (algebraMap R E β) ^ n = algebraMap K' E (b' : K') := by
    rw [← map_pow, hβ, ← IsScalarTower.algebraMap_apply, hbE]
  have h1 := algebraMap_hilbertNormResidue hζ' a hβE
  have h2 := algebraMap_hilbertNormResidue hζ (normUnits K K' a) hβ
  have h3 := restrictNormalHom_arithmeticFiniteArtin_normUnits K K' R E a
  apply (algebraMap K' E).injective
  rw [h1, ← IsScalarTower.algebraMap_apply K K' E, IsScalarTower.algebraMap_apply K R E, h2,
    map_div₀, ← h3]
  congr 1
  exact (AlgEquiv.restrictNormal_commutes
    (AlgEquiv.restrictScalarsHom K (arithmeticFiniteArtin K' E a)) R β).symm

end Langlands.KTheory
