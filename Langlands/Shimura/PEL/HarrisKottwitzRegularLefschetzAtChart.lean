import Langlands.Shimura.PEL.HarrisKottwitzRegularAmbientMeasures
import Langlands.Shimura.PEL.HarrisKottwitzRegularLefschetzComposition
import Langlands.Shimura.PEL.HarrisKottwitzRegularMeasureComparison
import Langlands.Shimura.PEL.HarrisKottwitzSmallTameFactor
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCountReflexExponent

/-! # The regular geometric side at an unramified Harris chart -/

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
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat) (U : SmallCMLevel D)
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

attribute [local instance] finiteAdelicMeasurableSpace finiteAdelicBorelSpace
  localPointsMeasurableSpace localPointsBorelSpace primeToPointsMeasurableSpace
  primeToPointsBorelSpace

local notation "σ" => D.rationalInvolution
local notation "levelU" => inverseOpposite U.obj
local notation "vθ" θ:arg => (harrisPlace p θ C.distinguishedEmbedding).1
local notation "frobAt" v:arg => localRestriction v
  (chosenClosureEmbedding (FinitePlace.embedding (K := F) v)) (geometricFrobeniusLift v)

variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

/-- At a chart whose level is the hyperspecial factor of `U`, the regular
count gives the geometric side with ambient measure normalized by the full
level. The geometric Frobenius is at the place defined by `θ`. -/
theorem cmHarrisTowerFixedHeckeGaloisTrace_regularGeometricSide_atChart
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
    (v : PrimeToFinitePlace p) (hv : (σ).LevelSmallAt U.obj v.1)
    (Kaway : Subgroup ((σ).PrimeToPoints p))
    (hsplit : (levelU).subgroup.map ((σ).finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (chart.level.comap ((σ).dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
    (θ : ℂ →+* PadicAlgCl p) (j : ℕ) (hj : 0 < j) (hℓ : ℓ.1 ≠ rationalPrimePlace p)
    (ι : Λ →+* ℂ) (s : Finset (σ).FiniteAdelicPoints) (weights : (σ).FiniteAdelicPoints → K)
    (hs : ∀ g ∈ s, (σ).finiteLocalMap (rationalPrimePlace p) g ∈
      Subgroup.map ((σ).finiteLocalMap (rationalPrimePlace p)).toMonoidHom (levelU).subgroup)
    (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (w : FinitePlacesAbove F (rationalPrimePlace q₀))
    (hreg : HasRegularSupportAt D U q₀ cq w s weights) :
    letI : Algebra K ℂ := (ι.comp (algebraMap K Λ)).toAlgebra
    ∀ (μreal : Measure (normOne σ)) [μreal.IsHaarMeasure]
      (χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ)
      (m : ℕ) (fInf : Fin m → KottwitzReal.TestFunction σ χ),
    HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
    0 < m →
    HasRegularStableOrbitalValues D C ρ μreal (packetAverage D fInf) →
    ∀ (T : TestDatum.{0, 0, 0, 0} chart (θ.comp (starRingEnd ℂ)) C.hodgeFunction j)
      (B : SphericalBaseChange (isCMSection_harrisCMSection E (algebraMap L F) τ₀) T),
    RegularStableOrbitalMatchingIdentity B →
    ∃ μH : Measure (QuotientPoints σ), IsProductHaar σ μreal (levelU).subgroup μH ∧
      ∃ Γ : GeometricSide σ μH (packetAverage D fInf)
          (heckeConvolution ι (levelHeckeCombination levelU Λ s weights)
            (splitLocalTest σ p Kaway B.fj)),
        ι (∑ i : Fin (2 * (n - 1) + 1), (-1 : Λ) ^ i.val *
          towerTrace(U, i.val, s, weights, (frobAt (vθ θ)) ^ j)) =
          (Nat.card (NumberFieldHasseKernel ℚ D.rationalGroupScheme) : ℂ) * Γ.value := by
  obtain ⟨V, hV, hU⟩ := exists_smallTameFactor_of_split D U Kp v hv
    (by simpa only [hchart] using hsplit)
  subst Kaway
  subst U
  let J := inverseOpposite (Kp.smallProductLevelFunctor.obj V).obj
  let awayLevel := inverseOpposite V.obj
  let : Algebra K ℂ := (ι.comp (algebraMap K Λ)).toAlgebra
  intro μreal _ χ m fInf hχ hm hreal
  let Result (k : ℕ) :=
    ∀ (T : TestDatum.{0, 0, 0, 0} chart (countReflexEmbedding θ) C.hodgeFunction k)
      (B : SphericalBaseChange (isCMSection_harrisCMSection E (algebraMap L F) τ₀) T),
    RegularStableOrbitalMatchingIdentity B →
    ∃ μH : Measure (QuotientPoints σ), IsProductHaar σ μreal J.subgroup μH ∧
      ∃ Γ : GeometricSide σ μH (packetAverage D fInf)
          (heckeConvolution ι (levelHeckeCombination J Λ s weights)
            (splitLocalTest σ p awayLevel.subgroup B.fj)),
        ι (∑ i : Fin (2 * (n - 1) + 1), (-1 : Λ) ^ i.val *
          towerTrace(Kp.smallProductLevelFunctor.obj V, i.val, s, weights, (frobAt (vθ θ)) ^ j)) =
          (Nat.card (NumberFieldHasseKernel ℚ D.rationalGroupScheme) : ℂ) * Γ.value
  change Result j
  rw [← countReflexExponent_eq C hn hunr θ j]
  intro T B hMatch
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  obtain ⟨μbase, μaway, μext, hBase, hAwayHaar, hExt, hbase, haway, hext, hμ⟩ :=
    exists_normalizedSplitHaar D C J awayLevel hsplit hdiv T μreal
  let μH := realFiniteAmbientMeasure μreal (splitFiniteAmbientMeasure p μbase μaway)
  let : μbase.IsHaarMeasure := hBase
  let : μaway.IsHaarMeasure := hAwayHaar
  let : μext.IsHaarMeasure := hExt
  let : μH.IsHaarMeasure := hμ.isHaarMeasure
  let : μH.IsMulRightInvariant := hμ.isMulRightInvariant
  let : μaway.IsMulRightInvariant :=
    isMulRightInvariant_away_of_splitProductHaar D C J μreal μbase μaway hμ
  let : μext.IsMulRightInvariant := isMulRightInvariant_extensionHaar D C T μext
  let : CharZero Λ := Algebra.charZero_of_charZero K Λ
  let Γ := geometricSide_splitLocalTest D C J awayLevel hsplit hdiv ι
    (levelHeckeCombination J Λ s weights) B.fj fInf hμ
  obtain ⟨M, I, S, hI, hS⟩ := exists_regularOrbitalMeasureComparison D C hdiv T μaway Γ μext
  refine ⟨μH, hμ, S, ?_⟩
  have heq := cmHarrisTowerFixedHeckeGaloisTrace_eq_regularGeometricSide
    dualityNaturality existence geometry q hRigid ρ Kp V ℓ lam hLefschetz hRep hEtale hGen
    hProper hCount hComparison hdiv hn hρ hunr chart hchart hsplit θ j hj T B hMatch hℓ
    ι s weights hs q₀ hq cq w hreg μaway μbase μext haway hbase hext μreal χ m fInf hχ hm
    hreal I M hI S hS
  have hplace := congrArg Subtype.val (harrisPlace_conjugatedBase (E := E) θ
    C.distinguishedEmbedding)
  rw [← hplace]
  exact heq

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
