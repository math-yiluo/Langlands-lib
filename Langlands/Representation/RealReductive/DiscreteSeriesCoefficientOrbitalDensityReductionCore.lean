import Langlands.Representation.RealReductive.CentralCharacterPairing
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientCharacterPairingStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityStatement
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.InverseCoefficientSchwartz
import Langlands.Representation.RealReductive.IwasawaCoordinatesExistence
import Langlands.Representation.RealReductive.SliceSchwartzTest
import Langlands.Representation.RealReductive.TemperedOrbitalSeparationStatement

/-! # From tempered separation to orbital density for discrete-series coefficients -/

noncomputable section

open MeasureTheory
open scoped Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The test function and coefficient are Schwartz on the norm-one group, and
central covariance makes all character pairings with the wrong central action zero. -/
theorem discreteSeriesCoefficientOrbitalDensity_of_temperedOrbitalSeparation
    (hdecay : DiscreteSeriesCoefficientDecayStatement.{u, v, w} R)
    (hpair : DiscreteSeriesCoefficientCharacterPairingStatement.{u, v, w, w'} R)
    (hseparation : TemperedOrbitalSeparationStatement.{u, v, w'} R) :
    DiscreteSeriesCoefficientOrbitalDensityStatement.{u, v, w, w'} R := by
  intro hR μ hμ χ hχ Z _ hZ κ _ π x d hirr hds hsplit hcenter hx φ hφ hφcov c f hvanish
  have hI : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hR
  obtain ⟨coordinates⟩ := R.nonempty_iwasawaCoordinates_of_jointEigenspaces
  have hχinv : Continuous (χ⁻¹ : R.splitComponent →* ℂˣ) := continuous_inv.comp hχ
  have hsplit' (a : R.splitComponent) (y : π.Space) :
      π.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y := by
    simpa only [Units.val_inv_eq_inv_val] using hsplit a y
  let b := R.normalizedInverseCoefficient π x d
  have hb : R.schwartzSpace coordinates b :=
    R.schwartzSpace_normalizedInverseCoefficient hdecay hI coordinates hμ hirr hds
      χ⁻¹ hχinv hsplit' hx
  have hφS := R.schwartzSpace_restrict_testFunction hI coordinates hφ
  have hf : R.schwartzSpace coordinates f := by
    change (fun g : R.zeroGroup => φ (g : G)) + c • b ∈ R.schwartzSubmodule coordinates
    exact (R.schwartzSubmodule coordinates).add_mem hφS
      ((R.schwartzSubmodule coordinates).smul_mem c hb)
  have hfcov (z : Z) (g : R.zeroGroup) : f ((z : R.zeroGroup) * g) = (κ z : ℂ) * f g := by
    have hbcov : b ((z : R.zeroGroup) * g) = (κ z : ℂ) * b g :=
      R.normalizedInverseCoefficient_mul π x d κ hcenter z g
    change φ ((z : R.zeroGroup) * g) + c * b ((z : R.zeroGroup) * g) =
      (κ z : ℂ) * (φ (g : G) + c * b g)
    rw [hφcov, hbcov]
    ring
  have hadm := isAdmissibleLC_of_isUnitaryOnZeroGroup R hI π hirr hds.1 χ⁻¹ hsplit'
  obtain ⟨ω, _, hω⟩ := (irreducibleAdmissibleCharacters 𝔸 G R π.toFrechet hirr hadm).1
  apply hseparation hR coordinates μ hμ χ hχ f hf
  intro τ Θ hτ htemp hτsplit hΘ
  have hφΘ := hΘ.2.1 φ hφ
  have hbΘ := (hpair hI μ hμ π χ ω hirr hds hsplit' hω x d hx τ Θ hτ htemp
    (fun a y => by simpa only [Units.val_inv_eq_inv_val] using hτsplit a y) hΘ).1
  refine ⟨?_, ?_⟩
  · have hprod : (fun g => f g * Θ g) =
        (fun g : R.zeroGroup => φ (g : G) * Θ g) + fun g => c * (b g * Θ g) := by
      funext g
      simp only [f, b, Pi.add_apply, add_mul, mul_assoc]
    rw [hprod]
    exact hφΘ.add (hbΘ.const_mul c)
  · by_cases hmatch : ∀ (z : Z) (y : τ.Space),
        τ.action ((z : R.zeroGroup) : G) y = (κ z : ℂ)⁻¹ • y
    · exact hvanish τ Θ hτ htemp hτsplit hmatch hΘ
    · exact R.integral_mul_temperedCharacter_eq_zero_of_central_mismatch
        hI hχ hτ htemp hτsplit hΘ hZ κ hfcov hmatch

end Langlands.RealReductive
