import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbert
import Langlands.Shimura.PEL.HarrisKottwitzSummandForms
import Langlands.Shimura.Unitary.SimilitudeAutomorphicTensorFactors

/-! # The inverse scale character on automorphic tensor factors -/

noncomputable section

open NumberField CategoryTheory MeasureTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Shimura.CentralSimpleUnitaryData.AutomorphicTensorFactors

open KottwitzGlobal KottwitzReal Langlands.Global Langlands.Global.RestrictionSplitCentre
  Langlands.GroupScheme Langlands.TraceFormula Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Z" => Subgroup.center ((s).Points ℝ)
local notation "Gf" => (s).FiniteAdelicPoints
local notation "z" => D.positiveRealScalarStabilizer C

variable {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)} {d N : ℕ}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  {J : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (T : D.AutomorphicTensorFactors C J.toForms)
  (hD : D.IsDivision) (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
  (hχ : Continuous χ)

local notation "ε" => inversePositiveScaleCharacter s χ

/-- Realize a tensor in the automorphic forms with the inverse scale character. -/
def inverseScaleTensor : T.archimedean ⊗[ℂ] T.finite →ₗ[ℂ]
    D.automorphicCharacterForms C z ε :=
  (J.inverseScaleForms hD χ hχ).comp T.realization.toLinearMap

omit [Module.Finite ℚ A] in
theorem range_inverseScaleTensor :
    (T.inverseScaleTensor hD χ hχ).range = (J.inverseScaleForms hD χ hχ).range := by
  ext φ
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨T.realization t, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨T.realization.symm w, by simp [inverseScaleTensor]⟩

/-- The inverse scale character multiplies the stabilizer action. -/
def inverseScaleCompactAction : Representation ℂ (D.archimedeanCentralizer C) T.archimedean :=
  twist ((ε).comp (harrisCompactScalar D C)) T.compactAction

/-- The inverse scale character adds its differential to the Lie algebra action. -/
def inverseScaleLieOperator (c : ℂ) (X : D.complexLieAlgebra) : Module.End ℂ T.archimedean :=
  T.lieAction X + D.adelicScaleLieCharacter C c X • LinearMap.id

omit [Module.Finite ℚ A] in
theorem inverseScaleTensor_compact (k : D.archimedeanCentralizer C)
    (t : T.archimedean ⊗[ℂ] T.finite) :
    T.inverseScaleTensor hD χ hχ (((T.inverseScaleCompactAction χ) k).rTensor T.finite t) =
      D.automorphicCharacterKAction C z ε (D.positiveRealScalarStabilizer_commute C) k
        (T.inverseScaleTensor hD χ hχ t) := by
  let a := (χ⁻¹ (scalarCentral s (harrisCompactScalar D C k).val) : ℂ)
  have ha : (T.inverseScaleCompactAction χ) k = a • T.compactAction k := by
    change (ε (harrisCompactScalar D C k) : ℂ) • T.compactAction k = _
    rw [inversePositiveScaleCharacter_apply]
    rfl
  have harg : ((T.inverseScaleCompactAction χ) k).rTensor T.finite t =
      a • (T.compactAction k).rTensor T.finite t := by
    simp only [ha, LinearMap.rTensor_smul, LinearMap.smul_apply]
  rw [harg, map_smul]
  apply Subtype.ext
  let w := T.realization t
  let y := T.realization ((T.compactAction k).rTensor T.finite t)
  let τ := D.automorphicAdelicScaleTwist C χ⁻¹ hχ.inv
  change a • τ (J.toForms y) = D.automorphicKAction C k (τ (J.toForms w))
  have hs : (adelicScaleCharacter s χ⁻¹ (k.val, 1) : ℂ) = a := by
    change (χ⁻¹ (scalarCentral s (scale s k.val * (finiteScale s 1).val⁻¹)) : ℂ) =
      (χ⁻¹ (scalarCentral s (harrisCompactScalar D C k).val) : ℂ)
    rw [harrisCompactScalar_val, _root_.map_one, OneMemClass.coe_one, inv_one, mul_one]
  rw [D.automorphicKAction_automorphicAdelicScaleTwist C χ⁻¹ hχ.inv k (J.toForms w), hs,
    ← T.intertwinesCompact k t]

variable [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)]

omit [Module.Finite ℚ A] in
theorem inverseScaleTensor_injective :
    Function.Injective (T.inverseScaleTensor hD χ hχ) :=
  (J.inverseScaleForms_injective hD χ hχ).comp T.realization.injective

omit [Module.Finite ℚ A] [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)] in
theorem inverseScaleTensor_lie {c : ℂ}
    (hc : ∀ t : ℝ, (χ⁻¹ (scalarCentral s (positiveRealScalarExp t).val) : ℂ) =
      Complex.exp (c * t))
    (X : D.complexLieAlgebra) (t : T.archimedean ⊗[ℂ] T.finite) :
    T.inverseScaleTensor hD χ hχ ((T.inverseScaleLieOperator c X).rTensor T.finite t) =
      D.automorphicCharacterLieAction C z ε (D.positiveRealScalarStabilizer_ad C) X
        (T.inverseScaleTensor hD χ hχ t) := by
  let a := D.adelicScaleLieCharacter C c X
  have harg : (T.inverseScaleLieOperator c X).rTensor T.finite t =
      (T.lieAction X).rTensor T.finite t + a • t := by
    change (T.lieAction X + a • LinearMap.id).rTensor T.finite t = _
    simp only [LinearMap.rTensor_add, LinearMap.add_apply, LinearMap.rTensor_smul,
      LinearMap.smul_apply, LinearMap.rTensor_id, LinearMap.id_apply]
  rw [harg]
  apply Subtype.ext
  let w := T.realization t
  let y := T.realization ((T.lieAction X).rTensor T.finite t)
  change (J.inverseScaleForms hD χ hχ
    (T.realization ((T.lieAction X).rTensor T.finite t + a • t))).val =
      D.automorphicLie C X (J.inverseScaleForms hD χ hχ w).val
  have hw : T.realization ((T.lieAction X).rTensor T.finite t + a • t) = y + a • w := by
    simp only [map_add, map_smul, w, y]
  rw [hw]
  exact (J.inverseScaleForms_lie hD χ hχ hc X w y (T.intertwinesLie X t)).symm

omit [Module.Finite ℚ A] [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)] in
set_option maxHeartbeats 3500000 in
theorem inverseScaleTensor_finite (g : Gf) (t : T.archimedean ⊗[ℂ] T.finite) :
    T.inverseScaleTensor hD χ hχ
      (((twist (finiteScaleTwistCharacter s χ)⁻¹ T.finiteAction) g).lTensor T.archimedean t) =
      D.automorphicCharacterFiniteAction C z ε g (T.inverseScaleTensor hD χ hχ t) := by
  let a := (finiteScaleTwistCharacter s χ⁻¹ g : ℂ)
  have harg : ((twist (finiteScaleTwistCharacter s χ)⁻¹ T.finiteAction) g).lTensor
      T.archimedean t = a • (T.finiteAction g).lTensor T.archimedean t := by
    change (a • T.finiteAction g).lTensor T.archimedean t = _
    simp only [LinearMap.lTensor_smul, LinearMap.smul_apply]
  rw [harg, map_smul]
  apply Subtype.ext
  let w := T.realization t
  let y := T.realization ((T.finiteAction g).lTensor T.archimedean t)
  let τ := D.automorphicAdelicScaleTwist C χ⁻¹ hχ.inv
  change a • τ (J.toForms y) = D.automorphicFiniteAction C g (τ (J.toForms w))
  rw [D.automorphicFiniteAction_automorphicAdelicScaleTwist C χ⁻¹ hχ.inv g (J.toForms w),
    ← T.intertwinesFinite g t]

end Langlands.Shimura.CentralSimpleUnitaryData.AutomorphicTensorFactors
