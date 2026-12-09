import Langlands.AbelianScheme.Tate.WeilGeometricTransportProof
import Langlands.GroupScheme.MuFiniteEtaleProof
import Langlands.Shimura.PEL.FormIsoTransport
import Langlands.Shimura.PEL.HarrisKottwitzPrimeToLevel

/-! # Path transport of localized Harris frames -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a b : HarrisGeometricPoint S}

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "Away" => (fun m : ℕ => Nat.Coprime m p)

/-- Transport a localized Harris frame along the away Tate and twist systems. -/
def AwayFrame.pathEquiv
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers) :
    X.AwayFrame hAway compatibility a ≃ X.AwayFrame hAway compatibility b := by
  letI := scalarExtensionAlgebraModule A A R
  letI := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk a.hom) hAway X.rationalAction
  letI := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk b.hom) hAway X.rationalAction
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk b.hom) hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk b.hom).left, ⊤) hAway
  let finiteMu (k : GroupScheme.Tate.Index Away) : IsFinite (GroupScheme.mu S k.val).X.hom :=
    (GroupScheme.muFiniteEtale S k.val k.property.1 (awayIndex_isUnit s k)).1
  let etaleMu (k : GroupScheme.Tate.Index Away) : Etale (GroupScheme.mu S k.val).X.hom :=
    (GroupScheme.muFiniteEtale S k.val k.property.1 (awayIndex_isUnit s k)).2
  refine FormIso.transport
    (Tate.primeToFiniteAdeleAlgebraTransport torsionFiniteEtale X.abelian p
      (awayIndex_isUnit s) hAway X.rationalAction γ)
    (TateTwist.Geometry.sectionPrimeToFiniteAdeleTransport hAway
      (hμfin := finiteMu) (hμet := etaleMu) γ) ?_
  intro x y
  have hWeil := (rationalWeilGeometricTransport
    P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
    P.stability compatibility S X.abelian X.dualWitness.hasDual X.dualWitness.geometry
    X.dualWitness.inverseBundle X.dualWitness.evaluation
    a.Ω b.Ω a.hom b.hom a.finiteFibers b.finiteFibers torsionFiniteEtale Away
    (awayIndex_isUnit s) finiteMu etaleMu γ).1 x
    (Tate.rationalHomMap (Over.mk a.hom) Away (homPToHom0 p _ _ X.polarization) y)
  have hmap := Tate.rationalTransport_homMap torsionFiniteEtale Away (awayIndex_isUnit s)
    (homPToHom0 p _ _ X.polarization) γ y
  erw [hmap] at hWeil
  simp only [awayAdelicWeilAlongHom0BilinearMap_apply, rationalWeilAlongHom0BilinearMap_apply,
    Tate.primeToFiniteAdeleAlgebraTransport_apply,
    TateTwist.Geometry.sectionPrimeToFiniteAdeleTransport_apply]
  exact hWeil.symm

@[simp] theorem AwayFrame.pathEquiv_apply
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers)
    (η : X.AwayFrame hAway compatibility a) (x : R ⊗[ℚ] A) :
    (AwayFrame.pathEquiv γ η).1 x = X.awayPath γ (η.1 x) := rfl

#print axioms AwayFrame.pathEquiv
#print axioms AwayFrame.pathEquiv_apply

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
