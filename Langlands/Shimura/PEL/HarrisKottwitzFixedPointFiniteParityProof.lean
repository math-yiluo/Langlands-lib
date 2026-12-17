import Langlands.Shimura.PEL.HarrisKottwitzFixedPointFiniteParity
import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualEvenComparisonProof
import Langlands.Shimura.PEL.HarrisKottwitzPrimitiveDifferences

/-! # Proof of finite parity for the fixed-point Dieudonné realization -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open VirtualReference VirtualWitt

open private geometricChar geometricClosed from
  Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPDifferencesProof

theorem harrisKottwitzFixedPointFiniteParity
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] [IsCMField K] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    {p : ℕ} [Fact p.Prime] (P : Prerequisites.{0})
    (v : FinitePlacesAbove K (rationalPrimePlace p)) {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (U : FrobeniusExtension.{0} p r)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
    (t : KottwitzTriple D p U.field.Carrier) :
    HarrisKottwitzFixedPointFiniteParityStatement D C P v hAway U compatibility B t := by
  intro hD hadm Z he
  let := geometricChar (v := v)
  let := geometricClosed (v := v)
  let d := VirtualDieudonne.primitiveSource p (LocalResidueClosure v.1)
  let cD := (VirtualDieudonne.primitiveSource_coherentDual p (LocalResidueClosure v.1)).some
  let Δ := d.withDual cD
  have hΔ : Δ = fixedPointDieudonne v := rfl
  have hm := hadm.matching.2.2
  have ha : VirtualReferenceConditions (D := D) U t.rational :=
    ⟨hadm.period, hadm.matching.1, hadm.regular, hadm.multiplier, t.delta, hadm.lattice, hm⟩
  have halt := VirtualDatum.alternatingFrame_of_coherent P Z.X.dualWitness d cD Z.X.polarization
    Z.X.isPolarization
  obtain ⟨b, ⟨q⟩⟩ := exists_atP_pairedFrame U t hm Z Δ hD hadm.regular hadm.cocharacter.1 halt (by
    let := (unramified U (LocalResidueClosure v.1)).embedding.toAlgebra
    obtain ⟨f⟩ := nonempty_frame U t.delta Z.X.toVirtualTwist Z.X.action d
      (initial U t hm Z hD Δ hadm.regular)
    exact ⟨f.η, f.injective, f.span, f.frobenius⟩)
  obtain ⟨b₀, ⟨frame⟩, parity⟩ := exists_normComparison U t hm Z compatibility d cD b
    VirtualCMModel.exists_geometricPeriod_index hD ha he hadm.unramified hadm.cocharacter q
  have hmatch : Z.X.MatchesAtP U Δ t.delta (Z.ρ b.val.val) :=
    q.isVirtualFrame C U t Δ _ _ _ _ (VirtualDatum.isWeilDual_weilTowerIso P Z.X.dualWitness Δ)
  rw [← hΔ]
  exact RationalAwayFrame.exists_differences compatibility U t Z hD hadm.regular
    hadm.matching.2.1 Δ b₀ b frame hmatch parity

/-- The geometric fibre case: for the representative of a regular class, at the
fixed-point extension and with the reference chosen by
`VirtualAdmissible.reference`, even degree gives local differences of even finite
parity for `fixedPointDieudonne v`. -/
theorem fixedPoint_finiteParity
    {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
    [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
    [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap F₀ K) τ₀)}
    {p : ℕ} [Fact p.Prime] (P : Prerequisites.{0})
    (v : FinitePlacesAbove K (rationalPrimePlace p))
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (hdiv : D.IsDivision) {θ : ℂ →+* PadicAlgCl p} {m : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction
      (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (i : frobeniusRegularEllipticClasses T) :
    VirtualAdmissible (fixedPointExtension c T hv) C T.geometric
        (tripleRepresentative D C T i.val) →
      Even (Module.finrank ℚ E * n) →
      ∃ Z' : VirtualReference C P v
          (FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m) hAway
          (tripleRepresentative D C T i.val).rational,
        ∃ β, Z'.Differences compatibility (fixedPointExtension c T hv)
            (tripleRepresentative D C T i.val) (fixedPointDieudonne v) β ∧
          β.FiniteParity F₀ := fun H he =>
  ⟨H.reference P v hAway hdiv, harrisKottwitzFixedPointFiniteParity D C P v hAway
    (fixedPointExtension c T hv) compatibility T.geometric (tripleRepresentative D C T i.val)
    hdiv H (H.reference P v hAway hdiv) he⟩

end Langlands.Shimura.PEL.KottwitzPointCount
