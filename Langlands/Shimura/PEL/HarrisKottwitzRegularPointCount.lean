import Langlands.Shimura.PEL.HarrisKottwitzPointCount
import Langlands.Shimura.PEL.HarrisKottwitzRegularTriples
import Langlands.Shimura.PEL.HarrisKottwitzSplitHaar
import Langlands.Shimura.Unitary.SimilitudeCentralizerPoints

/-! # The regular Harris point count with finite centralizer covolumes -/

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
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Haar factors at `p` and away from `p` for the finite adelic centralizer. -/
structure FiniteCentralizerHaar {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (τ : AlgebraInvolution ℚ B) (p : ℕ) [Fact p.Prime] where
  atP : Measure (τ.Points (BaseField p))
  away : Measure (τ.PrimeToPoints p)
  haar : (splitFiniteAmbientMeasure p atP away).IsHaarMeasure

/-- The finite adelic product of the two centralizer factors. -/
def FiniteCentralizerHaar.product {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {τ : AlgebraInvolution ℚ B} {p : ℕ} [Fact p.Prime]
    (μ : FiniteCentralizerHaar τ p) : Measure τ.FiniteAdelicPoints :=
  splitFiniteAmbientMeasure p μ.atP μ.away

/-- A finite adelic quotient measure normalized by counting on the rational diagonal. -/
structure FiniteCentralizerQuotient {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (τ : AlgebraInvolution ℚ B) (μ : Measure τ.FiniteAdelicPoints) where
  measure : Measure (LeftQuotient τ.finiteAdelicDiagonal.range)
  compatible : IsCompatible τ.finiteAdelicDiagonal.range μ Measure.count measure
  finiteMass : measure Set.univ < ∞

/-- The finite adelic covolume with counting measure on the rational points. -/
def FiniteCentralizerQuotient.covolume {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {τ : AlgebraInvolution ℚ B} {μ : Measure τ.FiniteAdelicPoints}
    (Q : FiniteCentralizerQuotient τ μ) : ℝ :=
  (Q.measure Set.univ).toReal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution

/-- The relative Hasse-kernel multiplicity for the rational centralizer. -/
def relativeHasseMultiplicity (γ : (σ).similitudes) : ℕ :=
  Nat.card (NumberFieldHasseKernel.Relative (rationalCentralizer D γ).hom)

section OrbitalData

variable {D} {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j)

local notation "Gaway" => (σ).PrimeToPoints p
local notation "LocalPoint" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable (t : KottwitzTriple D p T.extension.field.Carrier)

local notation "τ" => (σ).similitudeCentralizerInvolution t.rational

/-- Orbital measures for a regular triple and its finite adelic centralizer
covolume. The identifications of the centralizer factors are specified by
geometric conjugation at each place. -/
structure RegularTripleOrbitalData (μaway : Measure Gaway)
    (μp : letI := T.extension.localData.topology
      Measure T.ExtensionPoints) where
  away : RegularOrbitalMeasures (MonoidHom.id Gaway) μaway {t.away}
  atP : letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    RegularOrbitalMeasures T.twist μp {t.delta}
  awayEquiv : (τ).PrimeToPoints p ≃ₜ* twistedCentralizer (MonoidHom.id Gaway) t.away
  awayEquiv_spec : ∀ v : PrimeToFinitePlace p,
    let geom := (σ).pointsMap (IsScalarTower.toAlgHom ℚ (FiniteCompletion ℚ v.1)
      (AlgebraicClosure (FiniteCompletion ℚ v.1)))
    ∃ g : (σ).Points (AlgebraicClosure (FiniteCompletion ℚ v.1)),
      g * (σ).diagonalPoints _ t.rational * g⁻¹ =
        geom (DefiniteForms.primeToLocalMap σ p v t.away) ∧
      ∀ x : (τ).PrimeToPoints p,
        geom (DefiniteForms.primeToLocalMap σ p v (awayEquiv x).val) =
          g * geom (((σ).similitudeCentralizerPointsEquiv t.rational
            (FiniteCompletion ℚ v.1) (DefiniteForms.primeToLocalMap τ p v x)).val) * g⁻¹
  atPEquiv : letI := T.extension.localData.topology
    (τ).Points (BaseField p) ≃ₜ* twistedCentralizer T.twist t.delta
  atPEquiv_spec : letI := T.extension.localData.topology
    ∃ g : GeometricPoints D.toSecondKindInvolution p,
      g * baseGeometricPoints ((σ).diagonalPoints (BaseField p) t.rational : LocalPoint) * g⁻¹ =
        T.extensionGeometricPoints (T.norm t.delta) ∧
      ∀ x : (τ).Points (BaseField p),
        T.extensionGeometricPoints (atPEquiv x).val =
          g * baseGeometricPoints
            (((σ).similitudeCentralizerPointsEquiv t.rational (BaseField p) x).val : LocalPoint) *
            g⁻¹
  finite : FiniteCentralizerHaar τ p
  finite_atP : letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    finite.atP = (atP.centralizer ⟨t.delta, Set.mem_singleton _⟩).map atPEquiv.symm
  finite_away :
    finite.away = (away.centralizer ⟨t.away, Set.mem_singleton _⟩).map awayEquiv.symm
  finiteQuotient : FiniteCentralizerQuotient τ finite.product

variable {T t}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}

/-- The summand of the regular point count in covolume form. -/
def RegularTripleOrbitalData.term {μaway : Measure Gaway} (I : RegularTripleOrbitalData T t μaway μp)
    (h : Gaway → ℂ) (character : (σ).similitudes → ℂ) : ℂ :=
  letI := T.extension.localData.topology
  letI := T.extension.localData.valuativeRel
  letI := T.extension.localData.localField
  (relativeHasseMultiplicity D t.rational : ℂ) * (I.finiteQuotient.covolume : ℂ) *
    orbitalIntegral t.away (I.away.quotient ⟨t.away, Set.mem_singleton _⟩) h *
    twistedOrbitalIntegral T.twist t.delta (I.atP.quotient ⟨t.delta, Set.mem_singleton _⟩)
      (complexHeckeFunction T.phi) *
    character t.rational

end OrbitalData

section Statement

variable {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀] [IsCMField K]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀))
  (P : Prerequisites.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : RationalProfiniteIntegerAdeleComparison)
  {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
  {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff] [Module.Finite Kcoeff Vcoeff]
  (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff)

/-- The regular-support point count for the integral Harris moduli functor,
with the finite covolume and relative Hasse-kernel multiplicity of each triple. -/
def HarrisKottwitzRegularPointCountStatement : Prop :=
  D.IsDivision →
  Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (ρ.act (AlgebraicClosure Kcoeff))) →
  ∀ (p : ℕ) [Fact p.Prime],
    IsUnramifiedAt (rationalPrimePlace p) K →
    ∀ (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
      (Dat : HarrisKottwitzPrimeLocalDatum D C p)
      (Kp : PrimeLocalHyperspecialLevel D C p Dat)
      (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n),
    c.level = Kp.level.subgroup →
    ∀ (θ : ℂ →+* PadicAlgCl p) (j : ℕ), 0 < j →
    let θReflex := θ.comp (starRingEnd ℂ)
    let v := harrisPlace p θReflex C.distinguishedEmbedding
    let jReflex := inertiaDegree v * j / localDegree p θReflex C.hodgeFunction
    ∀ (T : TestDatum.{0, 0, 0, 0} c θReflex C.hodgeFunction jReflex)
      (U : TameLevel D p) (s : Finset ((σ).PrimeToPoints p)),
    TameLevelSufficientlySmall D p U →
    let transporter := fun g : (σ).PrimeToPoints p => MulOpposite.op g⁻¹
    let W := fun g : s => CompactOpenLevel.heckeLevel U U (transporter g.1)
    let a := fun g : s => CompactOpenLevel.heckeLeft U U (transporter g.1)
    let b := fun g : s => CompactOpenLevel.heckeRight U U (transporter g.1)
    ∀ (RU : IntegralRepresentation Dat P hAway compatibility U)
      (RW : ∀ g : s, IntegralRepresentation Dat P hAway compatibility (W g))
      (ℓ : PrimeToFinitePlace p)
      (lam : FinitePlacesAbove Kcoeff ℓ.1) (ι : FiniteCompletion Kcoeff lam.1 →+* ℂ)
      (weights : (σ).PrimeToPoints p → FiniteCompletion Kcoeff lam.1)
      (L : PointCountLevelCoefficients D (C := C) (Dat := Dat) v ρ ℓ lam RU)
      (M : ∀ g : s, PointCountHeckeCoefficients D (C := C) (Dat := Dat) v ρ ℓ lam
        RU L (transporter g.1) (RW g)),
    letI : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff (FiniteCompletion Kcoeff lam.1))).toAlgebra
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    ∀ (μaway : Measure ((σ).PrimeToPoints p)) [μaway.IsHaarMeasure]
      (μp : Measure T.ExtensionPoints) [μp.IsHaarMeasure],
    μaway ((CompactOpenLevel.inverseOpposite U).subgroup : Set _) = 1 →
    μp (T.extensionSubgroup : Set _) = 1 →
    ∀ (I : ∀ t : frobeniusRegularEllipticClasses T,
        RegularTripleOrbitalData T (tripleRepresentative D C T t.val) μaway μp)
      (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
      (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
      (w : FinitePlacesAbove K (rationalPrimePlace q₀)),
    let character := fun x : (σ).similitudes =>
      LinearMap.trace ℂ (ℂ ⊗[Kcoeff] Vcoeff)
        ((D.coefficientRepresentation ρ) ((σ).diagonalPoints ℝ x))
    let hTest := awayHeckeCombinationTest D U s weights ι
    HasRegularAwaySupportAt D q₀ hq cq w hTest →
    let fixedPointTrace := fun g : s =>
      traitFixedPointSum v (traitLevelMap v ((RW g).levelMap (a g) RU))
        (traitLevelMap v ((RW g).levelMap (b g) RU))
        (𝒪 := lam.1.adicCompletionIntegers Kcoeff) (FiniteCompletion Kcoeff lam.1)
        (M g).coefficientMap j / (M g).transportScalar
    let term := fun t => (I t).term hTest character
    (Function.support term).Finite ∧
      ι (∑ g : s, weights g.1 * fixedPointTrace g) =
      (Nat.card (NumberFieldHasseKernel ℚ D.rationalGroupScheme) : ℂ) *
        ∑ᶠ t, term t

end Statement

end Langlands.Shimura.PEL.KottwitzPointCount
