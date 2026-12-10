import Langlands.Shimura.PEL.HarrisKottwitzRegularPointCount
import Langlands.Shimura.PEL.HarrisKottwitzTameHeckePointCount
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparison

/-! # The regular point count at the selected Harris Hecke levels -/

noncomputable section

open NumberField MeasureTheory
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzGlobal
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Shimura.PEL.KottwitzPointCount
open scoped BigOperators TensorProduct Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)
variable {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp)
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)
variable (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h torsionFiniteEtale U.obj)
variable {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (U : SmallTameLevel D p)
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1)

local notation "σ" => D.rationalInvolution
local notation "Gaway" => (σ).PrimeToPoints p
local notation "Λ" => FiniteCompletion K lam.1
local notation "transporter" x:arg => MulOpposite.op ((x : Gaway)⁻¹)

/-- At the selected integral models, the regular point count gives the weighted
sum of the normalized tame Hecke fixed-point counts. -/
theorem weighted_tameHeckePointCount_eq_regularTripleSum
    (hCount : HarrisKottwitzRegularPointCountStatement D C P compatibility h ρ)
    (hdiv : D.IsDivision)
    (hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (hunr : IsUnramifiedAt (rationalPrimePlace p) F)
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (hc : c.level = Kp.level.subgroup)
    (θ : ℂ →+* PadicAlgCl p) (j : ℕ) (hj : 0 < j)
    (T : TestDatum.{0, 0, 0, 0} c (countReflexEmbedding θ) C.hodgeFunction
      (countReflexExponent θ C.distinguishedEmbedding C.hodgeFunction j))
    (ι : Λ →+* ℂ) (s : Finset Gaway) (weights : Gaway → K) :
    letI : Algebra K ℂ := (ι.comp (algebraMap K Λ)).toAlgebra
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    ∀ (μaway : Measure Gaway) [μaway.IsHaarMeasure]
      (μext : Measure T.ExtensionPoints) [μext.IsHaarMeasure],
    μaway ((inverseOpposite U.obj).subgroup : Set _) = 1 →
    μext (T.extensionSubgroup : Set _) = 1 →
    ∀ (I : ∀ t : frobeniusRegularEllipticClasses T,
        RegularTripleOrbitalData T (tripleRepresentative D C T t.val) μaway μext)
      (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
      (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
      (w : FinitePlacesAbove F (rationalPrimePlace q₀)),
    let hTest := awayHeckeCombinationTest D U.obj s ((algebraMap K Λ) ∘ weights) ι
    HasRegularAwaySupportAt D q₀ hq cq w hTest →
    let character := fun x : (σ).similitudes =>
      LinearMap.trace ℂ (ℂ ⊗[K] W)
        ((D.coefficientRepresentation ρ) ((σ).diagonalPoints ℝ x))
    let term := fun t => (I t).term hTest character
    let v := harrisPlace p (countReflexEmbedding θ) C.distinguishedEmbedding
    (Function.support term).Finite ∧
      ι (∑ x ∈ s, algebraMap K Λ (weights x) *
        cmHarrisTameHeckePointCount Kp hRep hEtale v dualityNaturality existence geometry
          hGen q hRigid U ρ ℓ lam (transporter x) j) =
        (Nat.card (NumberFieldHasseKernel ℚ D.rationalGroupScheme) : ℂ) * ∑ᶠ t, term t := by
  dsimp only
  intro μaway _ μext _ hμaway hμext I q₀ _ hq cq w hreg
  let v := harrisPlace p (countReflexEmbedding θ) C.distinguishedEmbedding
  let coeff := cmHarrisPointCountLambdaCoefficients Kp hRep hEtale dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam v
  let coefHecke (x : s) := cmHarrisPointCountHeckeCoefficients Kp hRep hEtale dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam (transporter x) v
  have hcount := hCount hdiv hρ p hunr hAway Dat Kp c hc θ j hj T U.obj s U.property
    (cmIntegralRepresentation hRep U)
    (fun x => cmIntegralRepresentation hRep (cmSmallTameHeckeLevel U (transporter x)))
    ℓ lam ι ((algebraMap K Λ) ∘ weights) coeff coefHecke μaway μext hμaway hμext I q₀ hq cq w hreg
  rw [← Finset.sum_coe_sort]
  exact hcount

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
