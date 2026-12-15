import Langlands.Shimura.PEL.HarrisKottwitzFiniteOrbitCount
import Langlands.Shimura.PEL.HarrisKottwitzOrbitFree
import Langlands.Shimura.PEL.HarrisKottwitzTraitTestClass

/-! # Supported level orbits of a regular Harris triple -/
noncomputable section

open MeasureTheory NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Shimura.LevelHecke
open Langlands.Shimura.KottwitzDual Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzGlobal
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open scoped BigOperators ENNReal TensorProduct Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
open Langlands.Shimura.AlgebraInvolution
set_option backward.isDefEq.respectTransparency.types false

private theorem orbit_secondCountable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (s : AlgebraInvolution ℚ B) (p : ℕ) [Fact p.Prime] :
    SecondCountableTopology (s.PrimeToPoints p) := by
  let := finiteAdeles_secondCountableTopology ℚ
  let := points_secondCountableTopology s (FiniteAdeles ℚ)
  exact ((localSplit p s).symm.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkRight (localSplit p s 1).1)).secondCountableTopology

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
variable {D} {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
  [IsCMField K] {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀)}
  {T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j}

local notation "Gaway" => (σ).PrimeToPoints p

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {t : KottwitzTriple D p T.extension.field.Carrier} {μaway : Measure Gaway}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  (I : RegularTripleOrbitalData T t μaway μp)

namespace RegularTripleOrbitalData

/-- The pairs of conjugators satisfying both tests, modulo the rational
centralizer on the left and the two levels on the right. -/
def levelOrbits (U : TameLevel D p) (g : TameGroup D p) :=
  letI := T.extension.localData.topology
  letI := T.extension.localData.valuativeRel
  letI := T.extension.localData.localField
  SupportedLevelOrbits I.diagonal
    ((CompactOpenLevel.inverseOpposite U).openSubgroup.prod T.extensionLevel.openSubgroup)
    (ordinaryTwistedTest T.twist t.away t.delta (awayDoubleCosetTest D U g)
      (complexHeckeFunction T.phi))

variable [μaway.IsHaarMeasure]

/-- Count the supported orbits for a single triple and a single correspondence. -/
theorem card_levelOrbits (U : TameLevel D p) (hU : TameLevelSufficientlySmall D p U)
    (g : TameGroup D p) [Finite (I.levelOrbits U g)] :
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    μp.IsHaarMeasure → μaway ((CompactOpenLevel.inverseOpposite U).subgroup : Set _) = 1 →
    μp (T.extensionSubgroup : Set _) = 1 →
    (Nat.card (I.levelOrbits U g) : ℂ) = (I.finiteQuotient.covolume : ℂ) *
      orbitalIntegral t.away (I.away.quotient ⟨t.away, rfl⟩) (awayDoubleCosetTest D U g) *
      twistedOrbitalIntegral T.twist t.delta (I.atP.quotient ⟨t.delta, rfl⟩)
        (complexHeckeFunction T.phi) := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  intro hp ha hm
  let := t2Space_primeToFiniteAdeles p
  let := locallyCompactSpace_primeToFiniteAdeles p
  let := (σ).points_t2Space (PrimeToFiniteAdeles p)
  let := (σ).points_locallyCompactSpace (PrimeToFiniteAdeles p)
  let := orbit_secondCountable σ p
  let := T.extension.localData.fieldT2
  let := extension_isTopologicalRing T
  let : LocallyCompactSpace T.extension.field.Carrier :=
    T.extension.localData.localField.toLocallyCompactSpace
  let := T.extension.localData.moduleTopology
  let : SecondCountableTopology T.extension.field.Carrier :=
    secondCountable_of_isModuleTopology (Padic p) T.extension.field.Carrier
  let := (σ).points_t2Space T.extension.field.Carrier
  let := (σ).points_locallyCompactSpace T.extension.field.Carrier
  let := points_secondCountableTopology σ T.extension.field.Carrier
  exact card_finiteOrbitDiagonal T.twist t.away t.delta I.awayEquiv I.atPEquiv μaway μp
    I.away I.atP I.finite I.finiteQuotient (continuous_twist T) I.finite_away I.finite_atP
    (CompactOpenLevel.inverseOpposite U) T.extensionLevel ha hm
    (fun l hl => (twist_mem_level_iff T l).mpr hl) g.unop⁻¹ T.representative
    (fun x _ => I.diagonal_free U hU x) (Equiv.refl (I.levelOrbits U g))

/-- Including relative multiplicity and the character gives the individual summand. -/
theorem term_eq_card_levelOrbits (U : TameLevel D p) (hU : TameLevelSufficientlySmall D p U)
    (g : TameGroup D p) [Finite (I.levelOrbits U g)] (χ : (σ).similitudes → ℂ) :
    letI := T.extension.localData.topology
    μp.IsHaarMeasure → μaway ((CompactOpenLevel.inverseOpposite U).subgroup : Set _) = 1 →
    μp (T.extensionSubgroup : Set _) = 1 →
    I.term (awayDoubleCosetTest D U g) χ = (relativeHasseMultiplicity D t.rational : ℂ) *
      (Nat.card (I.levelOrbits U g) : ℂ) * χ t.rational := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  intro hp ha hm
  rw [I.card_levelOrbits U hU g hp ha hm]
  simp only [term, mul_assoc]

end RegularTripleOrbitalData
end Langlands.Shimura.PEL.KottwitzPointCount
