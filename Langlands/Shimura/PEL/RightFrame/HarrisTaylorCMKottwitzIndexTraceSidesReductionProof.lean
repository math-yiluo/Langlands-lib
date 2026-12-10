import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzIndexTraceSidesReductionStatement
import Langlands.Shimura.Coefficients.AlgebraicIrreducibilityExtension
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling

/-! # Proof of the matched Harris Hecke–Frobenius trace from the index tests -/

noncomputable section

universe wS wR

open MeasureTheory

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global KottwitzReal
open Langlands.GaloisRepresentation (padicAlgClComplexEquiv coefficientCompletionEmbedding)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

/-- Apply the geometric and spectral comparisons to the singleton family of the second test. -/
theorem cmHarrisKottwitzMatchedHeckeFrobeniusTraceIndexReduction :
    CMHarrisKottwitzMatchedHeckeFrobeniusTraceIndexReductionStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U := by
  intro hgeom hspec hreal hdiv hn hρ s c
  obtain ⟨S, hS⟩ := hgeom hdiv hn hρ s c
  refine ⟨S, fun p₀ _ hp hunr c' Kaway hsplit θ j hj T B hB ℓ _ _ lam hℓ => ?_⟩
  let ι : FiniteCompletion K lam.1 →+* ℂ :=
    (padicAlgClComplexEquiv _).toRingHom.comp (coefficientCompletionEmbedding lam.1)
  let : _root_.Algebra K ℂ := (ι.comp (algebraMap K (FiniteCompletion K lam.1))).toAlgebra
  have hirr : IsIrreducibleCoefficient D ρ :=
    ρ.isIrreducible_pointRepresentation_of_absolute (T := ℂ) hρ
  obtain ⟨χ, hχ, hμ⟩ := hreal _ hirr hn
  obtain ⟨μ₁, hμ₁⟩ := exists_isHaarMeasure_normOne D.rationalInvolution
  obtain ⟨-, _f₁, f₂, -, hSO₂, htr⟩ := hμ μ₁ hμ₁
  let fInf : Fin 1 → TestFunction D.rationalInvolution χ := fun _ => f₂
  have havg : packetAverage D fInf = f₂.toFun := by
    funext g
    simp only [packetAverage, Nat.cast_one, inv_one, Fin.sum_univ_one, fInf, one_mul]
  have hSO : HasStableOrbitalValues D C ρ μ₁ (packetAverage D fInf) := havg.symm ▸ hSO₂
  have hn0 : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  obtain ⟨μH, hμH, Γ, hΓ⟩ :=
    hS p₀ hp hunr c' Kaway hsplit θ j hj T B hB ℓ lam hℓ ι χ μ₁ 1 fInf hχ Nat.one_pos hSO
  have hsp := hspec hdiv s c p₀ Kaway hsplit B.fj ℓ lam ι χ μ₁ 1 fInf n hχ Nat.one_pos hn0
    hSO (fun P hP => havg.symm ▸ (htr P hP).2.2.2) μH hμH Γ
  apply ι.injective
  rw [map_mul, map_natCast, hΓ, hsp]
  ring

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
