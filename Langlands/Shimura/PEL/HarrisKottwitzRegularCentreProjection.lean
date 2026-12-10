import Langlands.Shimura.PEL.HarrisKottwitzRegularRealTests
import Langlands.Shimura.PEL.HarrisKottwitzCentreProjectionOnLocus

/-! # Central projection on the regular semisimple locus -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField

namespace Langlands.Shimura.KottwitzReal

variable {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F]
    [Algebra E F] [Algebra.IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "Z₁" => ↥(Subgroup.center G ⊓ normOne σ)

/-- Compact central translation preserves the distinct roots of the real-place
characteristic polynomials. -/
theorem isRegularSemisimple_centreNormOne_mul (z : Z₁) {γ : G}
    (hγ : IsRegularSemisimple D C γ) : IsRegularSemisimple D C (z.val * γ) := by
  intro τ
  rw [charpoly_centreNormOne_mul D C z γ τ,
    Polynomial.roots_scaleRoots _ (centreMatrixScalar_ne_zero D C z τ).isUnit]
  exact (hγ τ).map (mul_right_injective₀ (centreMatrixScalar_ne_zero D C z τ))

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type} [AddCommGroup W] [Module L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Compact central projection preserves Kottwitz's stable orbital formula on the regular
semisimple locus and the Euler–Poincaré trace formula. -/
theorem regularCentreProjection : RegularCentreProjectionStatement D C ρ := by
  let : Module.Finite ℚ A := D.finite_rat
  intro χ hχ μ hμ f N hstable htrace
  exact exists_centrallyCovariant_with_stableOrbitalValuesAt_and_traces D C ρ hχ μ f N
    (fun z _ hγ => isRegularSemisimple_centreNormOne_mul D C z hγ) hstable htrace

end Langlands.Shimura.KottwitzReal
