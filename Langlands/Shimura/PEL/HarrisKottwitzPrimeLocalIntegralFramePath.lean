import Langlands.AbelianScheme.Tate.GlobalTorsionSections
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricPathProof
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIntegralFrame
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalLevelPath

/-! # Path transport of integral lifts of full level -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index toRational)
open Langlands.TateTwist.Divisibility (awayAdeleBasisOf)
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
    [Dat.ReferenceLattice]
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a b : HarrisGeometricPoint S} {η : X.AwayFrame hAway compatibility a}
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers)

local notation "Away" => (fun k : ℕ => Nat.Coprime k p)
local notation "Tₐ" => Over.mk a.hom
local notation "Tᵦ" => Over.mk b.hom
local notation "Gₐ" => Γ((Tₐ).left, ⊤)
local notation "Gᵦ" => Γ((Tᵦ).left, ⊤)
local notation "Af" => Global.PrimeToFiniteAdeles p
local notation "Z₀" => Global.PrimeToProfiniteIntegerRing p
local notation "g" => (Module.finrank ℚ E * n ^ 2)

omit [QuasiSeparatedSpace S] in
private theorem muFinite (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    (k : Index Away) : IsFinite (GroupScheme.mu S k.val).X.hom :=
  (GroupScheme.muFiniteEtale S k.val k.property.1 (awayIndex_isUnit s k)).1

omit [QuasiSeparatedSpace S] in
private theorem muEtale (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    (k : Index Away) : Etale (GroupScheme.mu S k.val).X.hom :=
  (GroupScheme.muFiniteEtale S k.val k.property.1 (awayIndex_isUnit s k)).2

omit [QuasiSeparatedSpace S] in
private def integralTwistPath :
    TateTwist.Divisibility.Away Gₐ p ≃ₗ[Z₀] TateTwist.Divisibility.Away Gᵦ p :=
  (TateTwist.Divisibility.awayLinearEquiv p (Scheme.ΓSpecIso (.of a.Ω)).commRingCatIsoToRingEquiv).trans
    ((TateTwist.Geometry.awayTransportLinearEquiv p
      (hμfin := muFinite s) (hμet := muEtale s) γ).trans
        (TateTwist.Divisibility.awayLinearEquiv p (Scheme.ΓSpecIso (.of b.Ω)).commRingCatIsoToRingEquiv).symm)

local notation "twistPath" => TateTwist.Geometry.sectionPrimeToFiniteAdeleTransport hAway
  (hμfin := muFinite s) (hμet := muEtale s) γ

omit [Dat.ReferenceLattice] in
private theorem awayWeil_path (x y : X.AwayTate a) :
    X.awayWeil hAway compatibility b (X.awayPath γ x) (X.awayPath γ y) =
      twistPath (X.awayWeil hAway compatibility a x y) := by
  have hw := (rationalWeilGeometricTransport
    P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
    P.stability compatibility S X.abelian X.dualWitness.hasDual X.dualWitness.geometry
    X.dualWitness.inverseBundle X.dualWitness.evaluation
    a.Ω b.Ω a.hom b.hom a.finiteFibers b.finiteFibers torsionFiniteEtale Away
    (awayIndex_isUnit s) (muFinite s) (muEtale s) γ).1 x
    (Tate.rationalHomMap Tₐ Away (homPToHom0 p _ _ X.polarization) y)
  have hm := Tate.rationalTransport_homMap torsionFiniteEtale Away (awayIndex_isUnit s)
    (homPToHom0 p _ _ X.polarization) γ y
  erw [hm] at hw
  simp only [awayAdelicWeilAlongHom0BilinearMap_apply, rationalWeilAlongHom0BilinearMap_apply,
    TateTwist.Geometry.sectionPrimeToFiniteAdeleTransport_apply]
  exact hw.symm

/-- Path transport preserves the integral Tate lattice and the integral twist
of a frame. -/
theorem isIntegral_pathEquiv (hint : η.IsIntegral) :
    (AwayFrame.pathEquiv γ η).IsIntegral := by
  constructor
  · intro w
    have hw := ((η.integralRealization hint).alongFramePath γ).mem_iff w
    change _ ↔ ∃ x : Tate.AwayAt X.abelian b.hom p,
      Tate.rationalIso (A := X.abelian) (B := X.abelian) Tᵦ Away
        (Functor.mapIso (primeToPRationalization p S)
          (Iso.refl (CoefficientExtension.of (R := PrimeLocalIntegers p) X.abelian)))
        (toRational X.abelian.toGrp Tᵦ Away x) = w at hw
    rw [Functor.mapIso_refl] at hw
    change _ ↔ ∃ x : Tate.AwayAt X.abelian b.hom p,
      Tate.rationalIso Tᵦ Away (Iso.refl (Rationalization.of X.abelian))
        (toRational X.abelian.toGrp Tᵦ Away x) = w at hw
    simpa only [Tate.rationalIso_refl, LinearEquiv.refl_apply] using hw
  · obtain ⟨hb₀, hb₁, basis, hb⟩ := hint.2
    refine ⟨hb₀, hb₁, basis.trans (integralTwistPath (s := s) γ), fun x y => ?_⟩
    simp only [Units.val_one, one_smul, AwayFrame.pathEquiv_apply, awayWeil_path] at hb ⊢
    rw [hb]
    let := TateTwist.Divisibility.primeToFiniteAdeleModule Gₐ hAway
    let := TateTwist.Divisibility.primeToFiniteAdeleModule Gᵦ hAway
    let r : Af := D.harrisHodgePELFormBaseChange C Af x y
    change twistPath (r • TateTwist.Divisibility.toRational Gₐ Away (basis 1)) =
      r • TateTwist.Divisibility.toRational Gᵦ Away (integralTwistPath (s := s) γ (basis 1))
    rw [map_smul]
    rfl

/-- Transport of the frame carries its ordered reduction to the values of the
same global full level at the endpoint. -/
theorem liftsFullLevel_pathEquiv (k : Index Away) {F : FullLevel X.abelian g k.val}
    (hη : η.LiftsFullLevel k F) : (AwayFrame.pathEquiv γ η).LiftsFullLevel k F := by
  obtain ⟨hint, hmark⟩ := hη
  let M := η.integralRealization hint
  let hint' := isIntegral_pathEquiv γ hint
  refine ⟨hint', fun i => ?_⟩
  let tr := Tate.levelTransport torsionFiniteEtale X.abelian k.val k.property.1
    (awayIndex_isUnit s k) γ
  have he (z : Dat.awayReferenceResidue k.val) :
      (M.alongFramePath γ).levelReductionEquiv k z = tr (M.levelReductionEquiv k z) := by
    refine Quotient.inductionOn' z ?_
    intro x
    change (M.alongFramePath γ).levelReductionEquiv k (QuotientAddGroup.mk x) =
      tr (M.levelReductionEquiv k (QuotientAddGroup.mk x))
    rw [LatticeRealization.levelReductionEquiv_mk, M.levelReductionEquiv_mk]
    exact M.levelReduction_alongFramePath γ k x
  change fibreTuple F.sections b.hom i =
    (M.alongFramePath γ).levelReductionEquiv k
      ((Dat.orderedAwayReferenceResidueCoordinates hAway k).symm (Pi.single i 1))
  rw [he, ← hmark i]
  exact Tate.levelRestrict_alongPath a.hom a.finiteFibers torsionFiniteEtale X.abelian
    k.val k.property.1 (awayIndex_isUnit s k) γ (F.sections i)

variable [IsLocallyNoetherian S]

/-- On a connected test scheme, an integral lift at one geometric point
gives an integral lift at every geometric point. -/
theorem exists_liftsFullLevel [ConnectedSpace S] (k : Index Away)
    {F : FullLevel X.abelian g k.val} (hη : η.LiftsFullLevel k F)
    (c : HarrisGeometricPoint S) :
    ∃ ξ : X.AwayFrame hAway compatibility c, ξ.LiftsFullLevel k F := by
  obtain ⟨δ⟩ := geometricPathExists a.hom c.hom a.finiteFibers c.finiteFibers
  exact ⟨AwayFrame.pathEquiv δ η, liftsFullLevel_pathEquiv δ k hη⟩

variable {U : TameLevel D p}
    (k : Index (fun m : ℕ => Nat.Coprime m p))
    (hU : U.subgroup = Dat.awayPrincipalCongruence k.val)
    (F : FullLevel X.abelian (Module.finrank ℚ E * n ^ 2) k.val)
    (hF : ∀ c : HarrisGeometricPoint S,
      ∃ ξ : X.AwayFrame hAway compatibility c, ξ.LiftsFullLevel k F)

/-- Pointwise integral lifts of an ordinary marking give a path-compatible
principal Harris level. -/
def levelOfFullLevel : X.AwayLevel hAway compatibility U where
  orbit c := TameOrbit.mk U (fun x => (hF c).choose.1 x)
  represented c := ⟨(hF c).choose, rfl⟩
  transport δ := by
    rw [TameOrbit.postcomp_mk]
    exact orbit_eq_of_liftsFullLevel _ k hU
      (liftsFullLevel_pathEquiv δ k ((hF _).choose_spec)) ((hF _).choose_spec)

theorem levelOfFullLevel_orbit (hη : η.LiftsFullLevel k F) :
    (levelOfFullLevel k hU F hF).orbit a = TameOrbit.mk U (fun x => η.1 x) :=
  orbit_eq_of_liftsFullLevel _ k hU (hF a).choose_spec hη

/-- Equality of principal orbits at a geometric point of a connected test
scheme identifies its entire Harris level with the one from the full level. -/
theorem eq_levelOfFullLevel [ConnectedSpace S]
    (level : X.AwayLevel hAway compatibility U)
    (hη : η.LiftsFullLevel k F)
    (hOrbit : level.orbit a = TameOrbit.mk U (fun x => η.1 x)) :
    level = levelOfFullLevel k hU F hF := by
  apply AwayLevel.ext_orbit
  intro c
  obtain ⟨δ⟩ := geometricPathExists a.hom c.hom a.finiteFibers c.finiteFibers
  rw [← level.transport δ, ← (levelOfFullLevel k hU F hF).transport δ,
    levelOfFullLevel_orbit k hU F hF hη, hOrbit]

#print axioms muFinite
#print axioms muEtale
#print axioms integralTwistPath
#print axioms awayWeil_path
#print axioms isIntegral_pathEquiv
#print axioms liftsFullLevel_pathEquiv
#print axioms exists_liftsFullLevel
#print axioms levelOfFullLevel
#print axioms levelOfFullLevel_orbit
#print axioms eq_levelOfFullLevel

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame
