import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Shimura.PEL.HarrisKottwitzPointCountCoefficients
import Langlands.Shimura.PEL.HarrisKottwitzPointCountTerms
import Langlands.Shimura.PEL.HarrisKottwitzTamagawa

/-! # Kottwitz's point count for the Harris integral moduli problem -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MeasureTheory NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.Coefficients
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Shimura.KottwitzDual
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open scoped BigOperators ENNReal TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

section FixedPoints

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove F (rationalPrimePlace p))
  {S C : Over (Spec (.of (CMIntegralTraitRing v.1)))} (a b : C ⟶ S)
  {𝒪 : Type} [CommRing 𝒪] (Klam : Type) [Field Klam] [Algebra 𝒪 Klam]
  {L : ℕᵒᵖ ⥤ ModuleSheaf S.left 𝒪}

/-- Kottwitz's fixed-point trace for a pair of trait-level maps. The coefficient map
first restricts to the closed fibre, then pulls back to the geometric correspondence. -/
def traitFixedPointSum (u : L ⋙ inverseImage b.left 𝒪 ⟶ L ⋙ inverseImage a.left 𝒪)
    (j : ℕ) : Klam :=
  let pr := placeGeometricSpecialToClosedFibre v.1 S.hom
  let prC := placeGeometricSpecialToClosedFibre v.1 C.hom
  let s := placeGeometricSpecialToResidueClosure v.1 S.hom
  let f₀ := placeClosedFibreStructure v.1 S.hom
  let Fj := placeGeometricSpecialFrobenius v.1 S.hom j
  let L₀ := L ⋙ inverseImage (pullback.fst S.hom (cmIntegralTraitClosedMap v.1)) 𝒪
  let u₀ := correspondenceCoefficient
    (pr := pullback.fst S.hom (cmIntegralTraitClosedMap v.1))
    (prC := pullback.fst C.hom (cmIntegralTraitClosedMap v.1)) (L := L)
    (closedLevelMap_fst v a) (closedLevelMap_fst v b) u
  let φ : (L₀ ⋙ inverseImage pr 𝒪) ⋙ inverseImage Fj 𝒪 ⟶ L₀ ⋙ inverseImage pr 𝒪 :=
    (Functor.associator L₀ (inverseImage pr 𝒪) (inverseImage Fj 𝒪)).hom ≫
    Functor.whiskerLeft L₀ (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr Fj j
      (placeGeometricSpecialFrobenius_closed v.1 S.hom j))
  let u' := correspondenceCoefficient (pr := pr) (prC := prC) (L := L₀)
    (geometricLevelMap_closed v a) (geometricLevelMap_closed v b) u₀
  fixedPointSum Klam s (Fj := Fj) (c₁' := geometricLevelMap v a) (c₂' := geometricLevelMap v b)
    (S := L₀ ⋙ inverseImage pr 𝒪) φ u'

end FixedPoints

section Statement

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀))
  (P : Prerequisites.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : RationalProfiniteIntegerAdeleComparison)
  {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
  {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff] [Module.Finite Kcoeff Vcoeff]
  (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff)

local notation "σ" => D.rationalInvolution

/-- Kottwitz's point count (5.1) for the integral Harris moduli functor. The weighted
fixed-point traces of the Frobenius-twisted correspondences of a Hecke element equal
the signed orbital sum over elliptic Kottwitz triple classes with the Hasse-kernel
multiplicity of the full moduli scheme. -/
def HarrisKottwitzPointCountStatement : Prop :=
  have := ‹Module.Finite Kcoeff Vcoeff›;
  have := ‹IsCMField F₀›;
  ∀ (hD : D.IsDivision),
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
    ∀ (G : HarrisTamagawaMeasure D C (CompactOpenLevel.inverseOpposite (Kp.productLevelFunctor.obj U)))
      (I : ∀ t : frobeniusEllipticClasses T,
        TripleOrbitalData T (tripleRepresentative D C T t) μaway μp),
    (∀ t, (I t).UsesTamagawaMeasures hD) →
    let character := fun x : (σ).similitudes =>
      LinearMap.trace ℂ (ℂ ⊗[Kcoeff] Vcoeff)
        ((D.coefficientRepresentation ρ) ((σ).diagonalPoints ℝ x))
    let hTest := awayHeckeCombinationTest D U s weights ι
    let fixedPointTrace := fun g : s =>
      traitFixedPointSum v (traitLevelMap v ((RW g).levelMap (a g) RU))
        (traitLevelMap v ((RW g).levelMap (b g) RU))
        (𝒪 := lam.1.adicCompletionIntegers Kcoeff) (FiniteCompletion Kcoeff lam.1)
        (M g).coefficientMap j / (M g).transportScalar
    let term := fun t => (I t).term hTest character
    (Function.support term).Finite ∧
      ι (∑ g : s, weights g.1 * fixedPointTrace g) =
      (Nat.card (NumberFieldHasseKernel ℚ D.rationalGroupScheme) : ℂ) *
        (KottwitzGlobal.tamagawaNumber (KottwitzGlobal.rationalSubgroup σ) G.covolume : ℂ) *
        ∑ᶠ t, term t

end Statement

end Langlands.Shimura.PEL.KottwitzPointCount
