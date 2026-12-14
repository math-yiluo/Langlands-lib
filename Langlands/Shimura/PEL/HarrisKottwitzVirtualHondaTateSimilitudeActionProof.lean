import Langlands.AbelianVariety.FiniteField.HondaTateExistenceProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateFieldActionProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateSimilitudeAction
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePowerProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateOccurrenceProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateFactorProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateBaseChangeProof

/-! # Action of the similitude field at the original period -/

open Langlands.AbelianScheme Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open IsDedekindDomain NumberField Langlands.Global
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

theorem virtualSimilitudeAction
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (hD : D.IsDivision) {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (v : FinitePlacesAbove K (rationalPrimePlace p)) (γ : D.rationalInvolution.similitudes) :
    VirtualSimilitudeActionStatement D C hD U v γ := by
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (D.similitudeSubfield γ) := NumberField.of_module_finite K _
  have : IsSimpleRing A := D.simple
  let a := (D.rationalInvolution.underlyingUnit γ : A)
  let g : D.similitudeSubfield γ := ⟨a, Algebra.self_mem_adjoin_singleton _ _⟩
  have hg : g ≠ 0 := by
    intro h
    exact (D.rationalInvolution.underlyingUnit γ).ne_zero (congrArg Subtype.val h)
  intro h
  obtain ⟨s, π, t, hs, hpow, _, _, hweil, _, d, hd, hi, hi'⟩ := virtualReferencePower D C hD U γ h
  let M := ↥(D.similitudeSubfield γ)
  obtain ⟨τ⟩ := (inferInstance : Nonempty (M →+* ℂ))
  have hp : (τ g) ^ s = τ π * τ t := by rw [← map_pow, hpow, map_mul]
  have hi₀ : IsIntegral ℤ ((d : ℂ) * τ t) := by
    simpa only [RingHom.toIntAlgHom_apply, map_mul, map_natCast] using hi.map τ.toIntAlgHom
  have hi₁ : IsIntegral ℤ ((d : ℂ) * (τ t)⁻¹) := by
    simpa only [RingHom.toIntAlgHom_apply, map_mul, map_natCast, Units.val_inv_eq_inv_val,
      map_inv₀] using hi'.map τ.toIntAlgHom
  have hc := GaloisField.card p r h.1.ne'
  obtain ⟨P, u, hu⟩ := virtualFiniteOccurrence p r s (GaloisField p r) (τ g) (τ π) (τ t)
    AbelianVariety.hondaTateExistence hc hs ((map_ne_zero τ).mpr hg) hp (hweil τ) ⟨d, hd, hi₀, hi₁⟩
  have hint : IsIntegral ℚ (τ g) := (IsIntegral.of_finite ℚ g).map τ.toRatAlgHom
  obtain ⟨B, w, hB, hpoly⟩ := virtualFiniteFactor p P u (τ g) hint (hu _ (minpoly.aeval ℚ _))
  obtain ⟨B', w', _, ρ, hρ, hρg, _⟩ := virtualFiniteFieldAction p B w g hB
    (hpoly.trans (minpoly.algHom_eq τ.toRatAlgHom τ.injective g))
  obtain ⟨X, e, hinj, he⟩ := virtualFiniteBaseChange v r B' w' h.1 (ringChar.eq _ p) hc
  exact ⟨X, e.comp ρ, hinj.comp hρ, (congrArg e hρg).trans he⟩

end Langlands.Shimura.PEL.KottwitzPointCount
