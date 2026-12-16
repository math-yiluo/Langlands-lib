import Langlands.Shimura.PEL.HarrisKottwitzMarkedDeterminant

/-! # Realization of the prime-local coordinate by a marked PEL tuple -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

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

open HarrisKottwitzPrimeLocalTuple
open KottwitzGlobal KottwitzDual KottwitzUnramified CrystalPeriod VirtualDatum
open scoped KottwitzLocal
open private FixedTuple.traitGeometricResidueChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

variable {v : FinitePlacesAbove K (rationalPrimePlace p)} {m : ℕ}
local notation "κ" => LocalResidueClosure v.1
local notation "r" => FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m
variable (v m) in
/-- A prime-local PEL tuple over the geometric point with marking, Frobenius
identification and both rational compatibility equations. -/
structure MarkedTuple (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (Z₀ : VirtualDatum C P v (r)) where
  tuple : HarrisKottwitzPrimeLocalTuple Dat P (traitGeometricBase v).obj.hom
  iso : Rationalization.of tuple.abelian ≅ Rationalization.of Z₀.abelian
  q : ℚˣ
  twist : MarkedTwist v m tuple.abelian (rationalEndConj iso Z₀.frobenius)
  action : tuple.rationalAction = (rationalEndConj iso).toAlgHom.comp Z₀.action
  polarization : tuple.dualWitness.rationalPullback P Z₀.dualWitness iso.hom Z₀.polarization =
    (q : ℚ) • homPToHom0 p _ _ tuple.polarization

private local instance : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

/-- Every conjugator in the local test gives a marked prime-local tuple
recovering the shifted integral coordinate. -/
def MarkedTupleRealizationStatement : Prop :=
  ∀ {E K A : Type}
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
    [IsCMField K] [Module.Finite ℚ A]
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {m : ℕ}
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction
      (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (_he : c.level = Kp.level.subgroup)
    (d : VirtualDieudonne.FiniteSource p (LocalResidueClosure v.1)) (w : d.D.CoherentDual)
    (Z₀ : VirtualDatum C P v (FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m))
    {δ : T.ExtensionPoints} (e : CrystalComparison T.extension Z₀ (d.withDual w) δ)
    (y : T.ExtensionPoints),
    (∃ k l : T.extensionSubgroup, y⁻¹ * δ * T.twist y = k.val * T.representative * l.val) →
    ∃ x : MarkedTuple v m Dat Z₀,
      let s := markingShift c T hv Z₀ (d.withDual w) e
      let z := (markingBack c T δ)^[s] y
      ∀ u : T.extension.field.Carrier ⊗[ℚ] A,
        (∀ b : ((d.withDual w).realization.obj (x.tuple.abelian.pDivisibleGroup p)).X,
          e.η u ((d.withDual w).pull p (LocalResidueClosure v.1) Z₀.abelian x.tuple.abelian x.iso.inv
            (1 ⊗ₜ[WittVector p (LocalResidueClosure v.1)] b)) ∈
              (algebraMap (WittVector p (LocalResidueClosure v.1))
                (FractionRing (WittVector p (LocalResidueClosure v.1)))).range) ↔
        u * (z.val.1 : T.extension.field.Carrier ⊗[ℚ] A) ∈ periodReference T.extension Dat

end Langlands.Shimura.PEL.KottwitzPointCount
