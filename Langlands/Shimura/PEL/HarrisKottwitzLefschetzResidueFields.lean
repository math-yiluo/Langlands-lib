import Langlands.Global.CompletionResidueAdic
import Langlands.Galois.FinitePlaceResidueCharacteristic
import Langlands.Galois.Local.SpectralProof
import Langlands.Shimura.Coefficients.Lattice
import Langlands.Shimura.PEL.HarrisKottwitzSpecialFrobenius
import Langlands.Shimura.Unitary.HarrisCMTypePlaces
import Mathlib.Algebra.Algebra.ZMod

/-! # Residue field comparisons for Lefschetz on a place model -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisKottwitz

open NumberField IsDedekindDomain IsLocalRing
open Langlands.GaloisRepresentation
open Langlands.Shimura.Coefficients
open scoped Valued

universe u v w

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

private theorem isAlgClosure_over_field_of_finite_base
    (k : Type u) (k₀ : Type v) (Ω : Type w) [Field k] [Field k₀] [Field Ω] [Finite k₀]
    [Algebra k Ω] [Algebra k₀ Ω] [IsAlgClosure k₀ Ω] : IsAlgClosure k Ω := by
  let p := ringChar k₀
  let : Fact p.Prime := ⟨FiniteField.ringChar_prime k₀⟩
  let : CharP Ω p := charP_of_injective_algebraMap (algebraMap k₀ Ω).injective p
  let : CharP k p := (Algebra.charP_iff k Ω p).mpr inferInstance
  let : Algebra (ZMod p) k₀ := ZMod.algebra k₀ p
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  let : Module.Finite (ZMod p) k₀ := Module.Finite.of_finite
  let : Algebra.IsAlgebraic (ZMod p) Ω := Algebra.IsAlgebraic.trans (ZMod p) k₀ Ω
  exact ⟨IsAlgClosure.isAlgClosed k₀, Algebra.IsAlgebraic.tower_top (K := ZMod p) k⟩

variable {F : Type u} [Field F] [NumberField F] (v : Langlands.Global.FinitePlace F)

local notation "O" => HeightOneSpectrum.valuationSubringAtPrime F v
local notation "k" => ResidueField O
local notation "κ" => LocalResidueClosure v
local notation "Fv" => Langlands.Global.FiniteCompletion F v

/-- The residue field algebra of the geometric point of the closed fibre. -/
abbrev placeClosedResidueAlgebra : Algebra k κ :=
  (localGeometricResidueMap v).toAlgebra

/-- The geometric residue point is defined over an algebraic closure of
the residue field of the place localization. -/
theorem placeClosedResidue_isAlgClosure :
    letI := placeClosedResidueAlgebra v
    IsAlgClosure k κ := by
  let := placeClosedResidueAlgebra v
  let : IsAlgClosure (ResidueField (Langlands.LocalGalois.baseIntegers Fv)) κ :=
    Langlands.LocalGalois.residueExtension_isAlgClosure Fv (AlgebraicClosure Fv)
  exact isAlgClosure_over_field_of_finite_base k (ResidueField (Langlands.LocalGalois.baseIntegers Fv)) κ

theorem placeResidueField_ringChar : ringChar k = residueCharacteristic v := by
  let : v.asIdeal.IsMaximal := v.isMaximal
  let e := IsLocalization.algEquiv v.asIdeal.primeCompl O (Localization.AtPrime v.asIdeal)
  let e' := RingEquiv.ofBijective
    (algebraMap (𝓞 F ⧸ v.asIdeal) (ResidueField (Localization.AtPrime v.asIdeal)))
    v.asIdeal.bijective_algebraMap_quotient_residueField
  let e'' := (ResidueField.mapEquiv e.toRingEquiv).trans e'.symm
  rw [ringChar.eq_iff]
  exact (e''.toRingHom.charP_iff e''.injective _).mpr inferInstance

variable {K : Type v} [Field K] [NumberField K] {ℓ : Langlands.Global.FinitePlace ℚ}
variable (l : Langlands.Global.AdelicFunctoriality.FinitePlacesAbove K ℓ)

theorem coefficientResidueField_ringChar :
    ringChar (ResidueField (CoefficientIntegers l.1)) = residueCharacteristic ℓ := by
  have h : ringChar (ResidueField (CoefficientIntegers l.1)) = residueCharacteristic l.1 := by
    let e := Langlands.Global.CompletionResidue.adicResidueEquiv K l.1
    rw [ringChar.eq_iff]
    exact (e.toRingHom.charP_iff e.injective _).mp inferInstance
  exact h.trans (residueCharacteristic_eq_of_liesOver ℓ l.1)

/-- Away from the rational place of the model, the coefficient residue
characteristic is different from the closed-fibre characteristic. -/
theorem coefficientResidueField_ringChar_ne {p₀ : ℕ} [Fact p₀.Prime]
    [v.asIdeal.LiesOver (rationalPrimePlace p₀).asIdeal] (hℓ : ℓ ≠ rationalPrimePlace p₀) :
    ringChar (ResidueField (CoefficientIntegers l.1)) ≠ ringChar k := by
  intro h
  have hv : residueCharacteristic v = p₀ :=
    (residueCharacteristic_eq_of_liesOver (rationalPrimePlace p₀) v).trans
      (residueCharacteristic_eq_of_natCast_mem Fact.out (natCast_mem_rationalPrimePlace p₀))
  have hc : residueCharacteristic ℓ = p₀ :=
    (coefficientResidueField_ringChar l).symm.trans (h.trans ((placeResidueField_ringChar v).trans hv))
  apply hℓ
  apply eq_rationalPrimePlace p₀
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← hc]
  exact CharP.cast_eq_zero (𝓞 ℚ ⧸ ℓ.asIdeal) (residueCharacteristic ℓ)

end Langlands.Shimura.PEL.HarrisKottwitz
