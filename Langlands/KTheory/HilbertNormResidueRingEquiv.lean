import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.LocalField.RingEquivTransport
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UniverseSemilinearNaturality

/-! # The Hilbert symbol along homeomorphic ring isomorphisms of local fields

If `e : F ≃+* F'` is a ring isomorphism of nonarchimedean local fields that is a
homeomorphism, then `e` carries the `n`-th Hilbert symbol of `F` to the `n`-th Hilbert symbol
of `F'`: `(e a, e b)_{F'} = e ((a, b)_F)`.
-/

noncomputable section

namespace Langlands.KTheory

open Polynomial
open Langlands.ClassFieldTheory.Local.Artin Langlands.ClassFieldTheory.Local.KummerNorm

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {F' : Type v} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F']
variable {n : ℕ} [NeZero n]

/-- A homeomorphic ring isomorphism of nonarchimedean local fields carries the Hilbert symbol
of `F` to the Hilbert symbol of `F'`. -/
theorem hilbertNormResidue_ringEquiv (e : F ≃+* F') (he : Continuous e)
    (he' : Continuous e.symm) (hζ : (primitiveRoots n F).Nonempty)
    (hζ' : (primitiveRoots n F').Nonempty) (a b : Fˣ) :
    hilbertNormResidue hζ' (Units.map e.toMonoidHom a) (Units.map e.toMonoidHom b) =
      e.toMulEquiv.restrictRootsOfUnity n (hilbertNormResidue hζ a b) := by
  let R := radicalField F n (b : F)
  have : IsAbelianGalois F R := isAbelianGalois_radicalField hζ b
  let ρ := rootOfSplitsXPowSubC (NeZero.pos n) (b : F) R
  have hρ : ρ ^ n = algebraMap F R (b : F) := rootOfSplitsXPowSubC_pow (b : F) R
  let _ : Algebra F F' := e.toRingHom.toAlgebra
  let _ : Algebra F' R := ((algebraMap F R).comp e.symm.toRingHom).toAlgebra
  have halg (y : F') : algebraMap F' R y = algebraMap F R (e.symm y) := rfl
  have : IsScalarTower F F' R := IsScalarTower.of_algebraMap_eq (fun x => by
    change algebraMap F R x = algebraMap F' R (e x)
    rw [halg, e.symm_apply_apply])
  have : FiniteDimensional F' R := Module.Finite.of_restrictScalars_finite F F' R
  have : IsAbelianGalois F' R := IsAbelianGalois.tower_top F F' R
  have hρ' : ρ ^ n = algebraMap F' R ((Units.map e.toMonoidHom b : F'ˣ) : F') := by
    rw [hρ, halg]
    change _ = algebraMap F R (e.symm (e (b : F)))
    rw [e.symm_apply_apply]
  have hcomm (x : F) : (RingEquiv.refl R) (algebraMap F R x) = algebraMap F' R (e x) := by
    rw [halg, e.symm_apply_apply]
    rfl
  have hArtin := LocalClassFieldTheory.Universe.abelianLocalArtinMonoidHom_semilinear_action
    F F' R R e (RingEquiv.refl R) hcomm
    (Langlands.LocalField.semilinearValuationCompatible e he he') a⁻¹ ρ
  simp only [RingEquiv.refl_apply] at hArtin
  have hσ : arithmeticFiniteArtin F' R (Units.map e.toMonoidHom a) ρ =
      arithmeticFiniteArtin F R a ρ := by
    rw [arithmeticFiniteArtin_apply, arithmeticFiniteArtin_apply, geometricFiniteArtin_apply,
      geometricFiniteArtin_apply, ← map_inv]
    exact hArtin.symm
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap F' R).injective
  rw [hilbertNormResidue_eq_kummerCharacter hζ' (Units.map e.toMonoidHom a) hρ',
    algebraMap_kummerCharacter, hσ, MulEquiv.restrictRootsOfUnity_coe_apply, halg]
  change _ = algebraMap F R (e.symm (e _))
  rw [e.symm_apply_apply, hilbertNormResidue_eq_kummerCharacter hζ a hρ,
    algebraMap_kummerCharacter]

/-- The pairing form of `hilbertNormResidue_ringEquiv`. -/
theorem hilbertNormResiduePairing_ringEquiv (e : F ≃+* F') (he : Continuous e)
    (he' : Continuous e.symm) (hζ : (primitiveRoots n F).Nonempty)
    (hζ' : (primitiveRoots n F').Nonempty) (a b : Fˣ) :
    hilbertNormResiduePairing hζ' (Units.map e.toMonoidHom a) (Units.map e.toMonoidHom b) =
      e.toMulEquiv.restrictRootsOfUnity n (hilbertNormResiduePairing hζ a b) :=
  hilbertNormResidue_ringEquiv e he he' hζ hζ' a b

end Langlands.KTheory
