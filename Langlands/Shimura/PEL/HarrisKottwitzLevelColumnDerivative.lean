import Langlands.Shimura.PEL.HarrisKottwitzLevelColumnCompact
import Langlands.Shimura.PEL.HarrisKottwitzNormOneRealRestriction
import Langlands.Shimura.PEL.HarrisKottwitzSummandForms

/-! # Norm-one derivatives of the real tensor column -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3600000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzReal KottwitzGlobal Langlands.Archimedean Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "𝔲₀" => (((s).baseChange ℝ).lieMultiplierHom D.injective_algebraMap_real).ker

variable {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  {J : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (T : D.AutomorphicTensorFactors C J.toForms)

set_option maxHeartbeats 5800000 in
/-- The norm-one real derivative of a tensor column is the column of the
archimedean Lie derivative. -/
theorem AutomorphicTensorFactors.columnMap_hasDerivAt
    [CompactSpace (CanonicalQuotient ℚ G)] (hD : D.IsDivision) (q : T.finite)
    (X : 𝔲₀) (u : T.archimedean) :
    HasDerivAt
      (fun t : ℝ => D.harrisNormOneRightAction hG (normOnePointsExp D C (t • X))
        (T.archimedeanHilbertSlice q u))
      (T.archimedeanHilbertSlice q (T.lieAction ((1 : ℂ) ⊗ₜ[ℝ] X.val) u)) 0 := by
  let χ : Subgroup.center ((s).Points ℝ) →* ℂˣ := 1
  have hχ : Continuous χ := continuous_const
  let t := u ⊗ₜ[ℂ] q
  let Y : D.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] X.val
  let w := T.realization t
  let y := T.realization ((T.lieAction Y).rTensor T.finite t)
  have hy : J.toForms y = D.automorphicLie C Y (J.toForms w) := T.intertwinesLie Y t
  have hz : D.adelicScaleLieCharacter C 0 Y = 0 := by
    simp [adelicScaleLieCharacter]
  have hc (a : ℝ) : ((χ⁻¹ : Subgroup.center ((s).Points ℝ) →* ℂˣ)
      (scalarCentral s (positiveRealScalarExp a).val) : ℂ) =
        Complex.exp ((0 : ℂ) * (a : ℂ)) := by
    simp [χ]
  have hLie :
      D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C)
        (inversePositiveScaleCharacter s χ) (D.positiveRealScalarStabilizer_ad C)
        Y (J.inverseScaleForms hD χ hχ w) = J.inverseScaleForms hD χ hχ y := by
    apply Subtype.ext
    change D.automorphicLie C Y (J.inverseScaleForms hD χ hχ w).val =
      (J.inverseScaleForms hD χ hχ y).val
    rw [J.inverseScaleForms_lie hD χ hχ hc Y w y hy, hz, zero_smul, add_zero]
  have hd := D.hasDerivAt_automorphicScaleTwistToL2_normOne C χ hD hG hχ X
    (J.inverseScaleForms hD χ hχ w)
  rw [hLie, J.automorphicScaleTwistToL2_inverseScaleForms hD χ hχ,
    J.automorphicScaleTwistToL2_inverseScaleForms hD χ hχ] at hd
  exact hd

end Langlands.Shimura.CentralSimpleUnitaryData
