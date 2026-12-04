import Langlands.Shimura.PEL.HarrisTaylorCMComponentAutomorphicFunctions
import Langlands.Shimura.Unitary.HarrisUnitaryComplexQuotientDifferential
import Langlands.Shimura.Unitary.HarrisNormOneRealLieChart

/-! # The norm-one differential of fixed-level automorphic restriction -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal
open Langlands.QuotientIntegration

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "j" => (σ).unitaryInclusion
local notation "τ" => D.rationalInvolution.baseChange ℝ
local notation "ν" => (τ).lieMultiplier D.injective_algebraMap_real
local notation "exp₁" => harrisUnitaryExp n I d
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "e" => D.realMatrixEquiv C
local notation "ι" => harrisUnitaryLieInclusion n I

local instance cmHarrisComponentDifferentialFintypeEmb : Fintype I := Fintype.ofFinite I

/-- In the real chart the exponential of a norm-one tangent is the norm-one
matrix exponential, with multiplier equal to one. -/
theorem cmHarris_pointsExp_normOne (Y : 𝔤₀) :
    ∃ X : D.realLieAlgebra,
      (D.complexLieChartEquiv C).symm (ι (HarrisUnitaryLieAlgebra.mk (Y : M))) =
        (1 : ℂ) ⊗ₜ[ℝ] X ∧
      ∀ s : ℝ, chart (D.pointsExp C (s • X)) = j (exp₁ (s • Y)) := by
  have hY := (mem_harrisUnitaryLieModel_iff (X := (Y : M))).1 Y.property
  have hr : ι (HarrisUnitaryLieAlgebra.mk (Y : M)) ∈ harrisRealForm n I d := by
    change (0 : ℂ).im = 0 ∧ (Y : M) + σ (Y : M) = algebraMap ℝ M (0 : ℂ).re
    simp only [Complex.zero_im, true_and, Complex.zero_re, map_zero, hY, add_neg_cancel]
  rw [← D.complexLieChartEquiv_image_realForm C] at hr
  obtain ⟨_, ⟨X, rfl⟩, hX⟩ := hr
  refine ⟨X, ?_, ?_⟩
  · rw [← hX, LieEquiv.symm_apply_apply]
  have hXm : e X = (Y : M) := by
    rw [D.complexLieChartEquiv_tmul C, one_smul] at hX
    exact congrArg HarrisLieAlgebra.matrices hX
  have hXν : ν X = 0 := by
    rw [D.complexLieChartEquiv_tmul C, one_smul] at hX
    have hν := congrArg HarrisLieAlgebra.factor hX
    exact Complex.ofReal_injective hν
  intro s
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change e (D.realExp C (s • (X : B))) = NormedSpace.exp (s • (Y : M))
    rw [D.realMatrixEquiv_realExp C, map_smul, hXm]
  · have hs : ν (s • X) = AlgebraInvolution.lieScalar (s • X).2 :=
      (τ).lieMultiplier_eq D.injective_algebraMap_real (s • X)
        (AlgebraInvolution.add_apply_eq_lieScalar (s • X).2)
    rw [map_smul, hXν, smul_zero] at hs
    apply Units.ext
    change Real.exp (AlgebraInvolution.lieScalar (s • X).2) = 1
    rw [← hs, Real.exp_zero]

variable (χ : positiveRealScalars →* ℂˣ) {U : SmallCMLevel D}

local notation "z" => D.positiveRealScalarStabilizer C
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "Forms" => fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ)
  (D.automorphicCharacterFiniteAction C z χ) Kf
local notation "πf" => D.automorphicCharacterLevelLieAction C z χ
  (D.positiveRealScalarStabilizer_ad C) Kf
local notation "inc" => (D.complexLieChartEquiv C).symm.toLieHom.comp ι
local notation "Δ(" S "," i ")" => cmHarrisComponentLattice D C U ((S).archimedean i) ((S).finiteAdelic i)

private theorem cmHarrisAutomorphicSmoothRestriction_lie_real (S : CMHarrisCompactComponents D C U)
    (Y : 𝔤₀) (f : Forms) (i : S.index) :
    cmHarrisAutomorphicSmoothRestriction D C χ S
        (πf (inc (HarrisUnitaryLieAlgebra.mk (Y : M))) f) i =
      harrisUnitarySmoothDifferential (Δ(S, i)) (HarrisUnitaryLieAlgebra.mk (Y : M))
        (cmHarrisAutomorphicSmoothRestriction D C χ S f i) := by
  let t := S.archimedean i
  let g := S.finiteAdelic i
  have hval (a : Forms) (u : G¹) :
      (cmHarrisAutomorphicSmoothRestriction D C χ S a i).val (leftQuotientMap (Δ(S, i)) u) =
        a.1.1.1 (cmHarrisRealPoint D C (t * j u), g) := rfl
  have hLie (X : D.realLieAlgebra) (x : D.rationalInvolution.Points ℝ) :
      (πf ((1 : ℂ) ⊗ₜ[ℝ] X) f).1.1.1 (x, g) =
        D.rightDerivative C X (fun y => f.1.1.1 (y, g)) x := by
    change (D.smoothLie C ((1 : ℂ) ⊗ₜ[ℝ] X) (D.automorphicToSmooth C f.1.1)).val (x, g) = _
    rw [D.smoothLie_tmul C, one_smul]
    rfl
  obtain ⟨X, hX, hExp⟩ := cmHarris_pointsExp_normOne D C Y
  rw [harrisUnitarySmoothDifferential_real]
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun u => ?_
  change (cmHarrisAutomorphicSmoothRestriction D C χ S
      (πf (inc (HarrisUnitaryLieAlgebra.mk (Y : M))) f) i).val (leftQuotientMap _ u) = _
  rw [hval, LieHom.comp_apply, LieEquiv.coe_toLieHom, hX, hLie,
    harrisUnitaryRealRightAction_apply]
  unfold CentralSimpleUnitaryData.rightDerivative harrisUnitaryRealRightDerivative
  congr 1
  funext s
  change f.1.1.1 (cmHarrisRealPoint D C (t * j u) * D.pointsExp C (s • X), g) =
    (cmHarrisAutomorphicSmoothRestriction D C χ S f i).val
      (leftQuotientMap (Δ(S, i)) (u * exp₁ (s • Y)))
  rw [hval, _root_.map_mul, ← mul_assoc, ← hExp, cmHarrisRealPoint_mul D C (t * j u),
    cmHarrisRealPoint_chart]

/-- Restriction to every arithmetic component intertwines the norm-one
complex Lie action. -/
theorem cmHarrisAutomorphicSmoothRestriction_lie (S : CMHarrisCompactComponents D C U)
    (X : HarrisUnitaryLieAlgebra n I) (f : Forms) (i : S.index) :
    cmHarrisAutomorphicSmoothRestriction D C χ S (πf (inc X) f) i =
      harrisUnitarySmoothDifferential (Δ(S, i)) X (cmHarrisAutomorphicSmoothRestriction D C χ S f i) := by
  obtain ⟨Y, Z, rfl⟩ : ∃ Y Z : 𝔤₀, X = HarrisUnitaryLieAlgebra.mk (Y : M) +
      (-Complex.I) • HarrisUnitaryLieAlgebra.mk (Z : M) :=
    exists_harrisUnitaryRealDirections X
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, cmHarrisAutomorphicSmoothRestriction_lie_real D C χ S]

/-- On actual real multiplier-kernel vectors, restriction intertwines the real right derivative. -/
theorem cmHarrisAutomorphicSmoothRestriction_normOneDirectional
    (S : CMHarrisCompactComponents D C U) (X : LinearMap.ker ν) (f : Forms) (i : S.index) :
    cmHarrisAutomorphicSmoothRestriction D C χ S (πf ((1 : ℂ) ⊗ₜ[ℝ] X.val) f) i =
      harrisUnitaryRealRightAction (Δ(S, i)) (D.normOneRealLieChart C X)
        (cmHarrisAutomorphicSmoothRestriction D C χ S f i) := by
  have h := cmHarrisAutomorphicSmoothRestriction_lie D C χ S
    (HarrisUnitaryLieAlgebra.mk (D.normOneRealLieChart C X : M)) f i
  rw [LieHom.comp_apply, LieEquiv.coe_toLieHom, ← D.normOneRealLieChart_complexInclusion C X,
    LieEquiv.symm_apply_apply, harrisUnitarySmoothDifferential_real] at h
  exact h

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
