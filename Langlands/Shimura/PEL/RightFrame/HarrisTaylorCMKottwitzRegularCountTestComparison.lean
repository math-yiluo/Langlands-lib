import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricSide
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLefschetz
import Langlands.Shimura.Unitary.KottwitzRegularStableMatching
import Mathlib.Algebra.Group.Equiv.Opposite

/-! # Transport of the Harris CM point-count test

The regular comparison uses spherical matching for the count datum. See
`notes/harris/kottwitz-count-target-test-comparison.md` for the local cosets,
the transport and the quotient measures.
-/

noncomputable section

open MeasureTheory NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzDual Langlands.Shimura.KottwitzUnramified
open scoped TensorProduct Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

universe u v

namespace Langlands.Shimura.KottwitzLocal

/-- Two realizations identify through the same embedded unramified field.
Compatibility with the arithmetic Frobenius follows from the embedding equality. -/
def FrobeniusExtension.IsIdentification {p r s : ℕ} [Fact p.Prime]
    (X : FrobeniusExtension.{u} p r) (Y : FrobeniusExtension.{v} p s)
    (e : X.field.Carrier ≃ₐ[ℚ_[p]] Y.field.Carrier) : Prop :=
  r = s ∧ Y.embedding.comp e.toAlgHom = X.embedding

end Langlands.Shimura.KottwitzLocal

namespace Langlands.Shimura.PEL.KottwitzPointCount

section Triple

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {p : ℕ} {M : Type u} [Field M] [Algebra ℚ M]

local notation "σ" => D.toSecondKindInvolution.rationalInvolution

/-- Inverse-opposite transport on the three entries of a triple.
It uses the same group isomorphism as the Hecke label `g ↦ op g⁻¹`. -/
def KottwitzTriple.ofInverseOpposite (rational : (σ).similitudesᵐᵒᵖ)
    (away : ((σ).PrimeToPoints p)ᵐᵒᵖ) (delta : ((σ).Points M)ᵐᵒᵖ) :
    KottwitzTriple D p M where
  rational := (MulEquiv.inv' _).symm rational
  away := (MulEquiv.inv' _).symm away
  delta := (MulEquiv.inv' _).symm delta

variable {M' : Type v} [Field M'] [Algebra ℚ M']

/-- Transport a triple by an isomorphism of its scalar fields, keeping the rational
and away entries fixed. For Frobenius fields the isomorphism identifies
their embeddings as in `KottwitzLocal.FrobeniusExtension.IsIdentification`. -/
def KottwitzTriple.mapExtension (t : KottwitzTriple D p M) (e : M ≃ₐ[ℚ] M') :
    KottwitzTriple D p M' where
  rational := t.rational
  away := t.away
  delta := (σ).pointsEquiv e t.delta

end Triple

section CountDatum

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- The embedding used for the count test after conjugation of the reflex scalar map. -/
abbrev countReflexEmbedding (θ : ℂ →+* PadicAlgCl p) : ℂ →+* PadicAlgCl p :=
  θ.comp (starRingEnd ℂ)

/-- The count exponent gives the unramified extension degree of the residue-field
Frobenius power `j` at the transported count place. -/
def countReflexExponent (θ : ℂ →+* PadicAlgCl p) (i₀ : K →+* ℂ)
    (nfun : (K →+* ℂ) → ℕ) (j : ℕ) : ℕ :=
  inertiaDegree (harrisPlace p (countReflexEmbedding θ) i₀) * j /
    localDegree p (countReflexEmbedding θ) nfun

end CountDatum

end Langlands.Shimura.PEL.KottwitzPointCount

namespace Langlands.Shimura.KottwitzGlobal

open Langlands.Shimura.AlgebraInvolution

/-- Insert an ordinary away Hecke label with local component `1` at `p`. -/
def awayHeckeLabel {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
    (p : ℕ) [Fact p.Prime] (σ : AlgebraInvolution ℚ A) :
    σ.PrimeToPoints p ↪ σ.FiniteAdelicPoints where
  toFun g := (localSplit p σ).symm (1, g)
  inj' _ _ h := congrArg Prod.snd ((localSplit p σ).symm.injective h)

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n : ℕ} {D : CentralSimpleUnitaryData E K A n}

local notation "σ" => D.rationalInvolution
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ

/-- A regular centralizer transport on points over a topological scalar ring.
In particular it acts on the two factors of the finite centralizer Haar. -/
def RegularCentralizerTransport.pointsContinuousEquiv
    {γ η : (σ).similitudes} (e : RegularCentralizerTransport D γ η)
    (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] :
    (τ γ).Points R ≃ₜ* (τ η).Points R :=
  let a := (σ).similitudeCentralizerConj γ η e.conjugator e.conjugates
  similitudePointsContinuousEquiv (τ γ) (τ η) R
    (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) a)
    (baseChange_congr_involution (τ γ) (τ η) a e.intertwines R)

end Langlands.Shimura.KottwitzGlobal

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.LevelHecke
open Langlands.Shimura.KottwitzGlobal Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzReal Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀))
  {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
  {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff] [Module.Finite Kcoeff Vcoeff]
  (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff)

local notation "σ" => D.rationalInvolution
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ

private local instance {p : ℕ} [Fact p.Prime] (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

/-- The regular point-count sum and the regular Lefschetz geometric side at an
away Hecke element. Both use the matching for the count datum at the conjugated
reflex embedding. The common finite and real centralizer Haar factors determine
the counting-normalized covolumes and the orbital quotient measures. -/
def CMHarrisKottwitzRegularCountTestComparisonStatement : Prop :=
  have := ‹Module.Finite Kcoeff Vcoeff›;
  have := ‹IsCMField F₀›;
  D.IsDivision →
  (3 ≤ n ∨ ∃ u, u ≠ C.distinguished) →
  Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (ρ.act (AlgebraicClosure Kcoeff))) →
  ∀ (p : ℕ) [Fact p.Prime],
    IsUnramifiedAt (rationalPrimePlace p) K →
    ∀ (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
      (U : TameLevel D p) (V : SmallCMLevel D),
    TameLevelSufficientlySmall D p U →
    let Kaway := (inverseOpposite U).subgroup
    let Kfinite := inverseOpposite V.obj
    Kfinite.subgroup.map ((σ).finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (c.level.comap ((σ).dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway →
    ∀ (θ : ℂ →+* PadicAlgCl p) (j : ℕ), 0 < j →
    let jReflex := countReflexExponent θ C.distinguishedEmbedding C.hodgeFunction j
    ∀ (T : TestDatum.{0, 0, 0, 0} c (countReflexEmbedding θ) C.hodgeFunction jReflex)
      (B : SphericalBaseChange (isCMSection_harrisCMSection E (algebraMap F₀ K) τ₀) T),
    RegularStableOrbitalMatchingIdentity B →
    ∀ (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove Kcoeff ℓ.1)
      (ι : FiniteCompletion Kcoeff lam.1 →+* ℂ)
      (s : Finset ((σ).PrimeToPoints p)) (weights : (σ).PrimeToPoints p → Kcoeff),
    letI : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff (FiniteCompletion Kcoeff lam.1))).toAlgebra
    let sFinite := s.map (awayHeckeLabel p σ)
    let weightsFinite := fun g : (σ).FiniteAdelicPoints => weights ((localSplit p σ g).2)
    let hTest := awayHeckeCombinationTest D U s
      ((algebraMap Kcoeff (FiniteCompletion Kcoeff lam.1)) ∘ weights) ι
    ∀ (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
      (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
      (w : FinitePlacesAbove K (rationalPrimePlace q₀)),
    HasRegularSupportAt D V q₀ cq w sFinite weightsFinite →
    HasRegularAwaySupportAt D q₀ hq cq w hTest →
    let finiteTest := heckeConvolution ι
      (levelHeckeCombination Kfinite (FiniteCompletion Kcoeff lam.1) sFinite weightsFinite)
      (splitLocalTest σ p Kaway B.fj)
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    ∀ (μaway : Measure ((σ).PrimeToPoints p)) [μaway.IsHaarMeasure]
      (μbase : Measure (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)))
      [μbase.IsHaarMeasure]
      (μext : Measure T.ExtensionPoints) [μext.IsHaarMeasure],
    μaway (Kaway : Set _) = 1 →
    μbase (c.level : Set _) = 1 →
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
    ∀ (Γ : GeometricSide σ μH realTest finiteTest),
    (∀ i, IsRegularRational D (Γ.rep i) →
      ∃ a : RegularRationalStableClass D,
        (σ).IsGeometricallyConjugate a.representative.val (Γ.rep i) ∧
        ∃ e : RegularCentralizerTransport D (M a).reference (Γ.rep i),
          Γ.centralizerMeasure i =
            (sliceProductMeasure (τ (M a).reference) (M a).real (M a).finite.product).map
              e.adelicEquiv) →
    let character := fun x : (σ).similitudes =>
      LinearMap.trace ℂ (ℂ ⊗[Kcoeff] Vcoeff)
        ((D.coefficientRepresentation ρ) ((σ).diagonalPoints ℝ x))
    let term := fun t : Index => (I t).term hTest character
    let hasseKernelCard : ℂ := Nat.card (NumberFieldHasseKernel ℚ D.rationalGroupScheme)
    (Function.support term).Finite ∧ hasseKernelCard * (∑ᶠ t, term t) = hasseKernelCard * Γ.value

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
