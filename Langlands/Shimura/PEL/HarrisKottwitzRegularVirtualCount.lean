import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualOccurrence

/-! # From the regular point count to polarized virtual occurrence -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

open scoped TensorProduct KottwitzLocal
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open MeasureTheory Langlands.TraceFormula Langlands.QuotientIntegration
open HarrisKottwitzPrimeLocalTuple HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricSpectrumChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius
open Langlands.BaseChange

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

section Model

variable (Dat : HarrisKottwitzPrimeLocalDatum D C p) (j : ℕ)
local notation "φ" => (traitGeometricFrobenius v j).hom.left
local notation "κ" => LocalResidueClosure v.1
local notation "hc" => FixedTuple.traitGeometricSpectrumChar (v := v)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of κ)))
private local instance : IsLocallyNoetherian (traitGeometricBase v).obj.left :=
  inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of κ)))

/-- An integral model in the virtual isogeny class, with the full determinant
condition built into the tuple, at the original arithmetic exponent. -/
def VirtualDatum.HasIntegralModel (Y : VirtualDatum C P v r) : Prop :=
  ∃ (B : HarrisKottwitzPrimeLocalTuple Dat P (traitGeometricBase v).obj.hom)
    (e : PrimeToPIso (B.pullbackOver φ (Over.w (traitGeometricFrobenius v j).hom)) B)
    (hφ : φ = (Spec (CommRingCat.of κ)).iterateFrobenius Fact.out hc r)
    (f : Rationalization.of B.abelian ≅ Rationalization.of Y.abelian) (q : ℚˣ),
    let π := endPToEnd0 p B.abelian (virtualFrobeniusP φ hc r hφ e.iso)
    e.scalar = Y.scalar ∧
    comp0 _ _ _ π.asHom f.hom = comp0 _ _ _ f.hom Y.frobeniusIso.hom ∧
    (∀ a : A, comp0 _ _ _ (B.rationalAction a).asHom f.hom =
      comp0 _ _ _ f.hom (Y.action a).asHom) ∧
    B.dualWitness.rationalPullback P Y.dualWitness f.hom Y.polarization =
      (q : ℚ) • homPToHom0 p _ _ B.polarization

end Model

section Lattice

variable (Dat : HarrisKottwitzPrimeLocalDatum D C p) (U : FrobeniusExtension.{0} p r)
local notation "J" => U.field.Carrier
local notation "V" => (J ⊗[ℚ] A)

/-- Base change of the self-dual lattice, translated by the classical frame. -/
def virtualCountLattice (x : D.rationalInvolution.Points J) : Submodule (virtualIntegers U) V :=
  let i := (IsScalarTower.toAlgHom ℚ ℚ_[p] J)
  Submodule.span (virtualIntegers U) ((fun z =>
    AlgebraInvolution.changeCoefficients i z * ((x⁻¹).val.1 : V)) '' (Dat.lattice : Set _))

/-- The order-stable lattice bounds with similitude self-duality. -/
def VirtualLatticeBounds (δ x : D.rationalInvolution.Points J) : Prop :=
  let Λ := virtualCountLattice Dat U x
  let O := virtualIntegers U
  Λ.FG ∧ Submodule.span J (Λ : Set V) = ⊤ ∧
    (∀ a : Dat.order, ∀ z ∈ Λ, (1 ⊗ₜ[ℚ] (a : A)) * z ∈ Λ) ∧
    (∃ d : Jˣ, ∀ z, z ∈ Λ ↔ ∀ y ∈ Λ,
      (d : J) * D.harrisHodgePELFormBaseChange C J z y ∈ O) ∧
    (Λ : Set V) ⊆ virtualPhi U δ '' (Λ : Set V) ∧
    ∀ z ∈ Λ, (p : J) • virtualPhi U δ z ∈ Λ

end Lattice

section Translation

variable [Module.Finite ℚ A] [IsCMField K]
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)

/-- The test function sees the unshifted coset. The quotient of lattices
is the Frobenius twist of the tangent space, hence uses the shifted coset. -/
def VirtualCountPosition (Dat : HarrisKottwitzPrimeLocalDatum D C p) (δ : T.ExtensionPoints) : Prop :=
  ∃ (y : T.ExtensionPoints) (k l : T.extensionSubgroup),
    y⁻¹ * δ * T.twist y = k.val * T.representative * l.val ∧
    let x := δ * T.twist y
    x⁻¹ * δ * T.twist x = T.twist k.val * T.twist T.representative * T.twist l.val ∧
    T.twist k.val ∈ T.extensionSubgroup ∧ T.twist l.val ∈ T.extensionSubgroup ∧
    VirtualLatticeBounds Dat T.extension δ x

/-- The local factor used in the regular orbital summand. -/
def VirtualCountContributes (a : frobeniusRegularEllipticClasses T)
    {μaway : Measure (D.rationalInvolution.PrimeToPoints p)}
    {μp : letI := T.extension.localData.topology
      Measure T.ExtensionPoints}
    (I : RegularTripleOrbitalData T (tripleRepresentative D C T a.val) μaway μp) : Prop :=
  letI := T.extension.localData.topology
  letI := T.extension.localData.valuativeRel
  letI := T.extension.localData.localField
  let t := tripleRepresentative D C T a.val
  twistedOrbitalIntegral T.twist t.delta (I.atP.quotient ⟨t.delta, Set.mem_singleton _⟩)
    (complexHeckeFunction T.phi) ≠ 0

end Translation

/-- Translation of nonzero regular twisted factors, followed by integral
realization in the virtual isogeny class furnished by occurrence. -/
def HarrisKottwitzRegularVirtualCountStatement
    {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)) (P : Prerequisites.{0})
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (h : RationalProfiniteIntegerAdeleComparison) : Prop :=
  D.IsDivision → ∀ (p : ℕ) [Fact p.Prime], IsUnramifiedAt (rationalPrimePlace p) K →
    ∀ (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
      (Dat : HarrisKottwitzPrimeLocalDatum D C p)
      (Kp : PrimeLocalHyperspecialLevel D C p Dat)
      (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n),
    c.level = Kp.level.subgroup →
    ∀ (θ : ℂ →+* PadicAlgCl p) (j : ℕ), 0 < j →
    let θReflex := θ.comp (starRingEnd ℂ)
    let v := harrisPlace p θReflex C.distinguishedEmbedding
    let f := localDegree p θReflex C.hodgeFunction
    let jReflex := inertiaDegree v * j / f
    ∀ T : TestDatum.{0, 0, 0, 0} c θReflex C.hodgeFunction jReflex,
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    ∀ (μaway : Measure (D.rationalInvolution.PrimeToPoints p)) [μaway.IsHaarMeasure]
      (μp : Measure T.ExtensionPoints) [μp.IsHaarMeasure]
      (a : frobeniusRegularEllipticClasses T)
      (I : RegularTripleOrbitalData T (tripleRepresentative D C T a.val) μaway μp),
    VirtualCountContributes T a I →
    let t := tripleRepresentative D C T a.val
    let r := f * jReflex
    r = inertiaDegree v * j ∧
    r = FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * j ∧
    t.norm (T.extension.frobenius.restrictScalars ℚ) r = T.norm t.delta ∧
    VirtualCountPosition T Dat t.delta ∧ VirtualAdmissible T.extension C T.geometric t ∧
    (VirtualOccurrence C P v hAway compatibility T.extension t →
      ∃ (Y : VirtualDatum C P v r) (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
        (Z : VirtualReference C P v r hAway t.rational) (b : VirtualChange (D := D) t.rational),
        Y.Realizes compatibility T.extension t hAway Δ ∧ Z.ChangedBy T.extension t b Y ∧
        Y.HasIntegralModel Dat j)

end Langlands.Shimura.PEL.KottwitzPointCount
