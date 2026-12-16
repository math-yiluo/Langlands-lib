import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualTuple

/-! # Recovery of geometric correspondence fixed points from translated tuples -/

open CategoryTheory AlgebraicGeometry Opposite NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

namespace IntegralRepresentation

/-- The translated isomorphism lifts to a geometric fixed point with an
intertwining comparison. The source-level isomorphism class alone determines
that point. -/
def TraitVirtualTupleRecoveryStatement {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}
    (v : FinitePlacesAbove K (rationalPrimePlace p))
    (RW : IntegralRepresentation Dat P hAway compatibility W)
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (a b : W ⟶ U) (m : ℕ)
    (hU : TameLevelSufficientlySmall D p U) : Prop :=
  let φ := traitGeometricFrobenius v m
  let Z := fixedPoints (placeGeometricSpecialToResidueClosure v.1 (traitModel v RU.scheme).hom)
      (geometricLevelMap v (traitLevelMap v (RW.levelMap a RU)))
      (geometricLevelMap v (traitLevelMap v (RW.levelMap b RU)))
      (placeGeometricSpecialFrobenius v.1 (traitModel v RU.scheme).hom m)
  let t := traitVirtualTuple v RW RU a b m hU
  (∀ (Y : WithAwayLevel (Dat := Dat) (P := P) (s := (traitGeometricBase v).obj.hom)
      hAway compatibility W)
    (e : WithAwayLevel.Iso ((Y.translate b).pullbackOver φ.hom.left (Over.w φ.hom))
      (Y.translate a)),
    ∃ (z : Z) (i : WithAwayLevel.Iso (t z).representative Y),
      (t z).virtualIso.trans (i.translate a) =
        ((i.translate b).pullbackOver φ.hom.left (Over.w φ.hom)).trans e) ∧
  (∀ z z' : Z, WithAwayLevel.Iso (t z).representative (t z').representative → z = z')

end IntegralRepresentation

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
