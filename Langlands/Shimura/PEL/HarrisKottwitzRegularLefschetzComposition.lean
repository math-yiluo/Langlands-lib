import Langlands.Shimura.PEL.HarrisKottwitzAwayHeckePointCount
import Langlands.Shimura.PEL.HarrisKottwitzRegularCountAtHeckeLevels
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAwayHeckeReindex

/-! # The regular geometric side at a split Harris level -/

noncomputable section

universe wS wR

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.CategoryTheory NumberField MeasureTheory
open Langlands.GroupScheme
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.GaloisRepresentation Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.AlgebraInvolution
open Langlands.Shimura.Coefficients Langlands.Shimura.DecompositionGroupAction
open Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.LevelHecke
open Langlands.Shimura.HeckeMultiplicityGaloisRepresentation (fixedVectorsHeckeMap)
open Langlands.Shimura.KottwitzGlobal Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzReal Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.SmallLevelGaloisTower
open scoped TensorProduct Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)
variable (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h torsionFiniteEtale U.obj)
variable [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat) (U : SmallTameLevel D p)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1)

local notation "Xbar" B:arg => (cmGeometricSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q).obj B
local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ.1
variable [∀ B : SmallCMLevel D, HasDerivedCategory.{wS} (ModuleSheaf (Xbar B) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

local notation "Λ" => FiniteCompletion K lam.1
local notation "towerTrace(" B ", " i ", " s ", " c ", " γ ")" =>
  cmHarrisTowerFixedHeckeGaloisTrace D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
    q ρ existence geometry hRigid B ℓ.1 lam i s c γ

local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gaway" => (σ).PrimeToPoints p
local notation "wide" => Kp.smallProductLevelFunctor.obj U
local notation "label" => awayHeckeLabel p σ

local notation "J" => inverseOpposite (wide).obj
local notation "Kaway" => (inverseOpposite U.obj).subgroup
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ
local notation "away" => fun g : Gf => (localSplit p σ g).2
local notation "countPlace" θ:arg =>
  harrisPlace p (countReflexEmbedding θ) C.distinguishedEmbedding
local notation "genericPlace" θ:arg =>
  (placeConj (E := E) (rationalPrimePlace p) (countPlace θ)).1
local notation "frob" θ:arg => localRestriction (genericPlace θ)
  (chosenClosureEmbedding (FinitePlace.embedding (K := F) (genericPlace θ)))
  (geometricFrobeniusLift (genericPlace θ))

variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

/-- At a split level with compatible centralizer Haar measures, the regular
count and its comparison with the test function identify the tower trace with
Kottwitz's geometric sum. -/
theorem cmHarrisTowerFixedHeckeGaloisTrace_eq_regularGeometricSide
    (hLefschetz : FrobeniusCorrespondenceLefschetzStatement.{0, 1, 1, 1})
    (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
    (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
    (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp)
    (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
    (hCount : HarrisKottwitzRegularPointCountStatement D C P compatibility h ρ)
    (hComparison : CMHarrisKottwitzRegularCountTestComparisonStatement D C ρ)
    (hdiv : D.IsDivision) (hn : 3 ≤ n ∨ ∃ u, u ≠ C.distinguished)
    (hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (hunr : IsUnramifiedAt (rationalPrimePlace p) F)
    (chart : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (hchart : chart.level = Kp.level.subgroup)
    (hsplit : (J).subgroup.map ((σ).finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (chart.level.comap ((σ).dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
    (θ : ℂ →+* PadicAlgCl p) (j : ℕ) (hj : 0 < j)
    (T : TestDatum.{0, 0, 0, 0} chart (countReflexEmbedding θ) C.hodgeFunction
      (countReflexExponent θ C.distinguishedEmbedding C.hodgeFunction j))
    (B : SphericalBaseChange (isCMSection_harrisCMSection E (algebraMap L F) τ₀) T)
    (hMatch : RegularStableOrbitalMatchingIdentity B) (hℓ : ℓ.1 ≠ rationalPrimePlace p)
    (ι : Λ →+* ℂ) (s : Finset Gf) (weights : Gf → K)
    (hs : ∀ g ∈ s, (σ).finiteLocalMap (rationalPrimePlace p) g ∈
      Subgroup.map ((σ).finiteLocalMap (rationalPrimePlace p)).toMonoidHom (J).subgroup)
    (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (w : FinitePlacesAbove F (rationalPrimePlace q₀))
    (hreg : HasRegularSupportAt D wide q₀ cq w s weights) :
    letI : Algebra K ℂ := (ι.comp (algebraMap K Λ)).toAlgebra
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    ∀ (μaway : Measure Gaway) [μaway.IsHaarMeasure]
      (μbase : Measure (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)))
      [μbase.IsHaarMeasure] (μext : Measure T.ExtensionPoints) [μext.IsHaarMeasure],
    μaway (Kaway : Set _) = 1 →
    μbase (chart.level : Set _) = 1 →
    μext (T.extensionSubgroup : Set _) = 1 →
    ∀ (μreal : Measure (normOne σ)) [μreal.IsHaarMeasure]
      (χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ)
      (m : ℕ) (fInf : Fin m → KottwitzReal.TestFunction σ χ),
    HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
    0 < m →
    let realTest := packetAverage D fInf
    HasRegularStableOrbitalValues D C ρ μreal realTest →
    let μH := realFiniteAmbientMeasure μreal (splitFiniteAmbientMeasure p μbase μaway)
    let Index := frobeniusRegularEllipticClasses T
    let representative := fun t : Index => tripleRepresentative D C T t.val
    ∀ (I : ∀ t : Index, RegularTripleOrbitalData T (representative t) μaway μext)
      (M : ∀ a : RegularRationalStableClass D, RegularStableCentralizerMeasures D a p),
    (∀ t : Index, ∃ a : RegularRationalStableClass D,
      (σ).IsGeometricallyConjugate a.representative.val (representative t).rational ∧
      ∃ e : RegularCentralizerTransport D (M a).reference (representative t).rational,
        (M a).finite.atP.map (e.pointsContinuousEquiv (BaseField p)) = (I t).finite.atP ∧
        (M a).finite.away.map (e.pointsContinuousEquiv (PrimeToFiniteAdeles p)) = (I t).finite.away) →
    let finiteTest := heckeConvolution ι (levelHeckeCombination J Λ s weights)
      (splitLocalTest σ p Kaway B.fj)
    ∀ (Γ : GeometricSide σ μH realTest finiteTest),
    (∀ i, IsRegularRational D (Γ.rep i) →
      ∃ a : RegularRationalStableClass D,
        (σ).IsGeometricallyConjugate a.representative.val (Γ.rep i) ∧
        ∃ e : RegularCentralizerTransport D (M a).reference (Γ.rep i),
          Γ.centralizerMeasure i =
            (sliceProductMeasure (τ (M a).reference) (M a).real (M a).finite.product).map
              e.adelicEquiv) →
    ι (∑ i : Fin (2 * (n - 1) + 1), (-1 : Λ) ^ i.val *
      towerTrace(wide, i.val, s, weights, (frob θ) ^ j)) =
      (Nat.card (NumberFieldHasseKernel ℚ D.rationalGroupScheme) : ℂ) * Γ.value := by
  dsimp only
  intro μaway _ μbase _ μext _ hμaway hμbase hμext μreal _ χ m fInf hχ hm hreal I M hI
  let sAway := awayHeckeSupport σ p s
  let cAway := awayHeckeWeights σ p s weights
  have hcomb : levelHeckeCombination J Λ s weights =
      levelHeckeCombination J Λ (sAway.map label) (fun g => cAway (away g)) :=
    levelHeckeCombination_eq_awayHeckeLabel σ p J hsplit s weights hs
  have hregLabels := hasRegularSupportAt_awayHeckeLabel D wide q₀ cq w hsplit s weights hs hreg
  have hregAway := hasRegularAwaySupportAt_of_labels D wide q₀ cq w hsplit U.obj rfl hq
    sAway cAway ι hregLabels
  have htrace : ∀ i, towerTrace(wide, i, s, weights, (frob θ) ^ j) =
      towerTrace(wide, i, sAway.map label, (fun g => cAway (away g)), (frob θ) ^ j) := by
    intro i
    unfold cmHarrisTowerFixedHeckeGaloisTrace
    rw [hcomb]
  have hlef := cmHarrisTowerFixedHeckeGaloisTrace_eq_awayPointCount_of_lefschetz
    dualityNaturality existence geometry q hRigid ρ Kp U ℓ lam hRep hEtale hGen
    (countPlace θ) hLefschetz hProper hdiv hn hℓ sAway cAway j hj
  have hcount := weighted_tameHeckePointCount_eq_regularTripleSum Kp hRep hEtale
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hCount hdiv hρ hunr
    chart hchart θ j hj T ι sAway cAway μaway μext hμaway hμext I q₀ hq cq w hregAway
  have hcompare := hComparison hdiv hn hρ p hunr chart U.obj wide U.property hsplit θ j hj T B
    hMatch ℓ lam ι sAway cAway q₀ hq cq w hregLabels hregAway μaway μbase μext
    hμaway hμbase hμext μreal χ m fInf hχ hm hreal I M hI
  dsimp only at hcompare
  rw [← hcomb] at hcompare
  intro Γ hΓ
  simp only [htrace, hlef]
  exact hcount.2.trans (hcompare Γ hΓ).2

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
