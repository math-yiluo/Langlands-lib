import Langlands.AbelianScheme.Tate.WeilRationalFunctorialityProof
import Langlands.Shimura.PEL.FormIsoTransport
import Langlands.Shimura.PEL.HarrisKottwitzPrimeToLevel

/-! # Transport of away frames by prime-to-`p` isomorphisms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL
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
    {P : Prerequisites.{0}} {S : Scheme.{0}}
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X Y : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    (e : PrimeToPIso X Y) (a : HarrisGeometricPoint S)

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "V" => R ⊗[ℚ] A
local notation "T" => Over.mk a.hom
local notation "Away" => (fun k : ℕ => Nat.Coprime k p)
local notation "q" => PrimeLocalIntegers.toRat p e.scalar.val
local notation "rat" => (CoefficientExtension.toRationalization
  (C := AbelianScheme S) (PrimeLocalIntegers.toRat p))
local notation "f₀" => homPToHom0 p X.abelian Y.abelian e.iso.hom

private theorem PrimeToPIso.rationalIntertwines (b : A) :
    comp0 X.abelian X.abelian Y.abelian (X.rationalAction b).asHom f₀ =
      comp0 X.abelian Y.abelian Y.abelian f₀ (Y.rationalAction b).asHom := by
  let αX := CategoryTheory.End.linearEquiv.toLinearMap.comp X.rationalAction.toLinearMap
  let αY := CategoryTheory.End.linearEquiv.toLinearMap.comp Y.rationalAction.toLinearMap
  let F : A →ₗ[ℚ] Hom0 X.abelian Y.abelian := ((comp0 X.abelian X.abelian Y.abelian).flip f₀).comp αX
  let G : A →ₗ[ℚ] Hom0 X.abelian Y.abelian := (comp0 X.abelian Y.abelian Y.abelian f₀).comp αY
  have he : F = G := by
    apply Dat.ratBasis.ext
    intro i
    change comp0 X.abelian X.abelian Y.abelian
        (X.rationalAction (Dat.ratBasis i)).asHom f₀ =
      comp0 X.abelian Y.abelian Y.abelian f₀
        (Y.rationalAction (Dat.ratBasis i)).asHom
    rw [Dat.ratBasis_apply, X.rationalAction_order, Y.rationalAction_order]
    have h := congrArg (homPToHom0 p X.abelian Y.abelian) (e.intertwines (Dat.basis i))
    change homPToHom0 p X.abelian Y.abelian
        (compP p X.abelian X.abelian Y.abelian (X.action (Dat.basis i)).asHom e.iso.hom) =
      homPToHom0 p X.abelian Y.abelian
        (compP p X.abelian Y.abelian Y.abelian e.iso.hom (Y.action (Dat.basis i)).asHom) at h
    rwa [homPToHom0_compP, homPToHom0_compP] at h
  exact LinearMap.congr_fun he b

variable [QuasiSeparatedSpace S]

/-- A prime-to-`p` isomorphism carries the rational away Weil form with the
same multiplier as the localized polarization. -/
theorem PrimeToPIso.awayWeil_awayMap (x y : X.AwayTate a) :
    Y.awayWeil hAway compatibility a (e.awayMap a x) (e.awayMap a y) =
      q • X.awayWeil hAway compatibility a x y := by
  let WX := X.dualWitness
  let WY := Y.dualWitness
  let pull := rationalDualPullbackHom0 P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability WX.hasDual WY.hasDual WX.geometry
    WY.geometry WX.inverseBundle WX.evaluation WY.inverseBundle WY.evaluation (WX.additivity P WY)
  let lam := homPToHom0 p Y.abelian (WY.dual P) Y.polarization
  have hpol : pull f₀ lam = q • homPToHom0 p X.abelian (WX.dual P) X.polarization := by
    have hp := congrArg (homPToHom0 p X.abelian (WX.dual P)) e.polarization_eq
    change homPToHom0 p X.abelian (WX.dual P) (WX.pullbackP P p WY e.iso.hom Y.polarization) =
      homPToHom0 p X.abelian (WX.dual P) (e.scalar.val • X.polarization) at hp
    rw [homPToHom0_smul] at hp
    rw [← hp]
    simp only [pull, lam, DualWitness.pullbackP, rationalDualPullbackHom0, homPToHom0_compP,
      DualWitness.homPToHom0_dualP]
    rfl
  let pairing := rationalWeilAlongHom0BilinearMap P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability WX.hasDual WX.geometry
    WX.inverseBundle WX.evaluation compatibility T
  have hpair := rationalWeilAlongHom0BilinearMap_pullback
    P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
    P.stability WX.hasDual WY.hasDual WX.geometry WY.geometry WX.inverseBundle WX.evaluation
    WY.inverseBundle WY.evaluation (WX.additivity P WY) compatibility rationalWeilFunctoriality
    T Away f₀ lam x y
  simp only [awayWeil, awayAdelicWeilAlongHom0BilinearMap_apply, PrimeToPIso.awayMap]
  refine hpair.trans ?_
  change pairing (pull f₀ lam) Away x y =
    q • pairing (homPToHom0 p X.abelian (WX.dual P) X.polarization) Away x y
  rw [hpol]
  dsimp only [pairing]
  rw [rationalWeilAlongHom0BilinearMap_smul]

/-- Transport a compatible away frame by the localized isomorphism, scaling its
twist trivialization by the polarization multiplier. -/
def PrimeToPIso.awayFrameEquiv : X.AwayFrame hAway compatibility a ≃
    Y.AwayFrame hAway compatibility a := by
  let := scalarExtensionAlgebraModule A A R
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian T hAway X.rationalAction
  let := Tate.primeToFiniteAdeleAlgebraModule Y.abelian T hAway Y.rationalAction
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp T hAway
  let := GroupScheme.Tate.primeToFiniteAdeleModule Y.abelian.toGrp T hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((T).left, ⊤) hAway
  let u := Units.map ((algebraMap ℚ R).comp (PrimeLocalIntegers.toRat p)).toMonoidHom e.scalar
  refine FormIso.transport
    (Tate.primeToFiniteAdeleAlgebraIso T hAway X.rationalAction Y.rationalAction
      (Functor.mapIso rat e.iso) e.rationalIntertwines)
    (LinearEquiv.smulOfUnit u) ?_
  intro x y
  refine (e.awayWeil_awayMap a x y).trans ?_
  exact (TateTwist.Divisibility.primeToFiniteAdeleAction_diagonal Γ((T).left, ⊤) hAway q _).symm

@[simp] theorem PrimeToPIso.awayFrameEquiv_apply
    (η : X.AwayFrame hAway compatibility a) (x : V) :
    (e.awayFrameEquiv a η).1 x = e.awayMap a (η.1 x) := rfl

variable {a} {b : HarrisGeometricPoint S}

omit [QuasiSeparatedSpace S] in
private theorem PrimeToPIso.awayMap_awayPath
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers) :
    Y.awayPath γ ∘ e.awayMap a = e.awayMap b ∘ X.awayPath γ := by
  funext x
  exact Tate.rationalTransport_homMap torsionFiniteEtale Away (awayIndex_isUnit s) f₀ γ x

variable [IsLocallyNoetherian S]

/-- Apply a prime-to-`p` isomorphism to a family of compatible away-level orbits. -/
def PrimeToPIso.transportLevel {U : TameLevel D p}
    (level : X.AwayLevel hAway compatibility U) : Y.AwayLevel hAway compatibility U where
  orbit b := TameOrbit.postcomp (e.awayMap b) (level.orbit b)
  represented b := by
    obtain ⟨η, hη⟩ := level.represented b
    exact ⟨e.awayFrameEquiv b η, by rw [hη, TameOrbit.postcomp_mk]; rfl⟩
  transport γ := by rw [TameOrbit.postcomp_comp, e.awayMap_awayPath γ,
    ← TameOrbit.postcomp_comp, level.transport γ]

#print axioms PrimeToPIso.rationalIntertwines
#print axioms PrimeToPIso.awayWeil_awayMap
#print axioms PrimeToPIso.awayFrameEquiv
#print axioms PrimeToPIso.awayFrameEquiv_apply
#print axioms PrimeToPIso.awayMap_awayPath
#print axioms PrimeToPIso.transportLevel

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
