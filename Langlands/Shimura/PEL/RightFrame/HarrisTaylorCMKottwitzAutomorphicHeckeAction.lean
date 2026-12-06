import Langlands.Shimura.LevelHeckeScalarExtension
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicL2
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelTrace

/-! # The finite Hecke action in the compact quotient realization -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

open NumberField MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal LevelHecke

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "Gℝ" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => (normOne σ)
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable (μH : Measure (QuotientPoints σ)) (ν : Measure (LeftQuotient (rationalSubgroup σ)))
  (hν : IsCompatible (rationalSubgroup σ) μH Measure.count ν)
  (χ : Subgroup.center (AlgebraInvolution.Points σ ℝ) →* ℂˣ)

local notation "π" => quotientRightRegular Λ ν hν.right_invariant
local notation "V" => Lp ℂ 2 ν

/-- The finite action on the quotient Hilbert space after extending the
adelic action at the inverse split central character. -/
def quotientFiniteRepresentation : Representation ℂ Gf V :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
    ((adelicActionOfQuotient σ χ π).comp (MonoidHom.inr Gℝ Gf))

theorem quotientFiniteRepresentation_apply (g : Gf) (x : V) :
    quotientFiniteRepresentation σ μH ν hν χ g x =
      (finiteScaleCharacter σ χ g : ℂ) • π ((1, g) : H) x := by
  have hg := congrArg (fun T : V →L[ℂ] V => T x) (adelicActionOfQuotient_finite σ χ π g)
  exact hg

theorem fixedVectors_quotientFiniteRepresentation (J : Subgroup Gf)
    (hJ : IsCompact (J : Set Gf)) :
    fixedVectors (quotientFiniteRepresentation σ μH ν hν χ) J =
      quotientLevelFixed σ μH ν hν J := by
  ext x
  have h (g : Gf) (hg : g ∈ J) :
      quotientFiniteRepresentation σ μH ν hν χ g x = π ((1, g) : H) x := by
    rw [quotientFiniteRepresentation_apply, finiteScaleCharacter_eq_one_of_mem_compact σ χ J hJ hg,
      Units.val_one, one_smul]
  constructor
  · intro hx g hg
    rw [← h g hg]
    exact hx ⟨g, hg⟩
  · intro hx g
    change quotientFiniteRepresentation σ μH ν hν χ g.val x = x
    rw [h g.val g.prop]
    exact hx g.val g.prop

/-- The ordinary finite Hecke operator after changing coefficients is the
weighted coset operator in the quotient coordinates. -/
theorem quotientFiniteRepresentation_heckeAct {J : Subgroup Gf} {R : Type*} [CommRing R]
    (emb : R →+* ℂ) (w : LevelHeckeAlgebra R J)
    (x : fixedVectors (quotientFiniteRepresentation σ μH ν hν χ) J) :
    (heckeAct (quotientFiniteRepresentation σ μH ν hν χ) J J
      (changeCoefficientRing J emb w) x : V) =
      finiteScaleTwistedHeckeSum σ ((π).comp (MonoidHom.inr G₁ Gf)) χ emb w.val x.val := by
  rw [heckeAct_apply (quotientFiniteRepresentation σ μH ν hν χ) J J
    (changeCoefficientRing J emb w) x, finiteScaleTwistedHeckeSum_apply]
  let coeffs : Gf ⧸ J →₀ R := w.val
  let term (q : Gf ⧸ J) (c : ℂ) : V :=
    c • quotientFiniteRepresentation σ μH ν hν χ q.out x.val
  calc
    (Finsupp.mapRange emb emb.map_zero coeffs).sum term = coeffs.sum (fun q c => term q (emb c)) :=
      Finsupp.sum_mapRange_index (hf := emb.map_zero) (fun q => zero_smul ℂ
        (quotientFiniteRepresentation σ μH ν hν χ q.out x.val))
    _ = _ := Finsupp.sum_congr fun q _ => by
      change emb (coeffs q) • quotientFiniteRepresentation σ μH ν hν χ q.out x.val = _
      rw [quotientFiniteRepresentation_apply, smul_smul, mul_comm (emb (coeffs q))]
      rfl

end Langlands.Shimura.KottwitzGlobal

namespace Langlands.Shimura.CentralSimpleUnitaryData

open LevelHecke KottwitzReal KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution

variable (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution))) [IsFiniteMeasure ν]
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)

local notation "πf" => D.automorphicCharacterFiniteAction C
  (D.positiveRealScalarStabilizer C) (D.kottwitzPositiveScalarCharacter χ)

local notation "Forms" => D.automorphicCharacterForms C
  (D.positiveRealScalarStabilizer C) (D.kottwitzPositiveScalarCharacter χ)

local notation "πQ" => quotientFiniteRepresentation σ μH ν hν χ

/-- The map from the fixed-character forms into the compact quotient Hilbert space
is equivariant for the finite action with the scale character. -/
def kottwitzAutomorphicL2Intertwiner : (πf).IntertwiningMap πQ :=
  LinearMap.intertwiningMap_of_isIntertwiningMap πf πQ (D.kottwitzAutomorphicL2 C χ ν) (by
    intro g x
    rw [quotientFiniteRepresentation_apply]
    exact D.kottwitzAutomorphicL2_finite_translate C χ ν hν.right_invariant g x)

theorem kottwitzAutomorphicL2Intertwiner_heckeAct {J : Subgroup Gf} {R : Type*} [CommRing R]
    (emb : R →+* ℂ) (w : LevelHeckeAlgebra R J) :
    let m : fixedVectors (V := Forms) (πf) J →ₗ[ℂ] fixedVectors (V := Lp ℂ 2 ν) (πQ) J :=
      fixedVectorsMap (D.kottwitzAutomorphicL2Intertwiner C χ μH ν hν) J
    let a : HeckeSpace ℂ J J := changeCoefficientRing J emb w
    ∀ x : fixedVectors (R := ℂ) (V := Forms) (πf) J,
      m (heckeAct (V := Forms) (πf) J J a x) = heckeAct (V := Lp ℂ 2 ν) (πQ) J J a (m x) := by
  intro m a x
  exact fixedVectorsMap_heckeAct (D.kottwitzAutomorphicL2Intertwiner C χ μH ν hν) J J a x

end Langlands.Shimura.CentralSimpleUnitaryData
