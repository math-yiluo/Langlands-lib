import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFullLevel
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIntegralFrame
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIsoFrames
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalNormalizedTuple

/-! # The finite marking of a normalized Harris tuple -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index away_toRational_injective toRational)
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
    [IsLocallyNoetherian S] [ConnectedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a : HarrisGeometricPoint S} {η : X.AwayFrame hAway compatibility a}
    {M : η.LatticeRealization} (N : M.NormalizedPolarization)

local notation "T" => Over.mk a.hom
local notation "Away" => (fun k : ℕ => Nat.Coprime k p)
local notation "Λ" => Dat.awayReferenceLattice
local notation "rat" => primeToPRationalization p S

/-- Pull the given away frame back to the abelian scheme with the actual
normalized polarization. -/
def NormalizedPolarization.frame : N.tuple.AwayFrame hAway compatibility a :=
  N.tupleIso.symm.awayFrameEquiv a η

theorem NormalizedPolarization.frame_apply_reference (x : Λ) :
    N.frame.1 x = toRational M.abelian.toGrp T Away (M.referenceLatticeEquiv x) := by
  let e := Tate.rationalIso T Away (Functor.mapIso rat M.iso)
  change e.symm (η.1 x) = toRational M.abelian.toGrp T Away (M.referenceLatticeEquiv x)
  exact e.symm_apply_eq.mpr (M.referenceLatticeEquiv_apply x).symm

/-- The pulled-back frame has the prescribed integral Tate lattice and an
integral twist for the normalized polarization. -/
theorem NormalizedPolarization.frame_isIntegral : N.frame.IsIntegral := by
  constructor
  · intro w
    change (∃ x ∈ Λ, N.frame.1 x = w) ↔
      ∃ x : Tate.AwayAt M.abelian a.hom p, toRational M.abelian.toGrp T Away x = w
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨M.referenceLatticeEquiv ⟨x, hx⟩, (N.frame_apply_reference ⟨x, hx⟩).symm.trans he⟩
    · rintro ⟨x, rfl⟩
      let y := M.referenceLatticeEquiv.symm x
      exact ⟨y, y.property, (N.frame_apply_reference y).trans
        (congrArg (toRational M.abelian.toGrp T Away) (M.referenceLatticeEquiv.apply_symm_apply x))⟩
  · refine ⟨by simp, by simp, ?_⟩
    obtain ⟨b, hb⟩ := N.normalizes.2.2
    refine ⟨b, fun x y => ?_⟩
    simp only [Units.val_one, one_smul, NormalizedPolarization.frame, PrimeToPIso.awayFrameEquiv_apply]
    have hq : PrimeLocalIntegers.toRat p N.tupleIso.symm.scalar.val = N.scalar.val := by
      change PrimeLocalIntegers.toRat p ((N.localScalar⁻¹)⁻¹ : (PrimeLocalIntegers p)ˣ).val = _
      rw [inv_inv, N.localScalar_eq]
    exact (N.tupleIso.symm.awayWeil_awayMap a (η.1 x) (η.1 y)).trans (hq ▸ hb x y)

variable {U : TameLevel D p}

/-- Carry the original level to the normalized Harris tuple. -/
def NormalizedPolarization.withAwayLevel (level : X.AwayLevel hAway compatibility U) :
    WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility U :=
  ⟨N.tuple, N.tupleIso.symm.transportLevel level⟩

/-- Normalization preserves the isomorphism class with its full tame level. -/
def NormalizedPolarization.withAwayLevelIso (level : X.AwayLevel hAway compatibility U) :
    WithAwayLevel.Iso ⟨X, level⟩ (N.withAwayLevel level) :=
  ⟨N.tupleIso.symm, fun _ => rfl⟩

theorem NormalizedPolarization.withAwayLevel_orbit (level : X.AwayLevel hAway compatibility U)
    (hη : level.orbit a = TameOrbit.mk U (fun x => η.1 x)) :
    (N.withAwayLevel level).level.orbit a = TameOrbit.mk U (fun x => N.frame.1 x) := by
  change TameOrbit.postcomp (N.tupleIso.symm.awayMap a) (level.orbit a) = _
  rw [hη, TameOrbit.postcomp_mk]
  rfl

theorem NormalizedPolarization.frame_levelReductionEquiv (k : Index Away) :
    (N.frame.integralRealization N.frame_isIntegral).levelReductionEquiv k = M.levelReductionEquiv k := by
  apply AddEquiv.ext
  intro z
  refine Quotient.inductionOn' z ?_
  intro x
  change (N.frame.integralRealization N.frame_isIntegral).levelReductionEquiv k (QuotientAddGroup.mk x) =
    M.levelReductionEquiv k (QuotientAddGroup.mk x)
  rw [LatticeRealization.levelReductionEquiv_mk, M.levelReductionEquiv_mk]
  apply congrArg (GroupScheme.Tate.evaluation M.abelian.toGrp T Away k)
  apply away_toRational_injective M.abelian.toGrp T p
  exact (N.frame.integralRealization_referenceLatticeEquiv N.frame_isIntegral x).trans
    (N.frame_apply_reference x)

/-- The integral frame on the normalized tuple gives the ordinary ordered full
level constructed by descent of the original principal marking. -/
theorem NormalizedPolarization.frame_liftsPrincipalFullLevel (k : Index Away)
    (hU : U.subgroup = Dat.awayPrincipalCongruence k.val)
    (level : X.AwayLevel hAway compatibility U)
    (hη : level.orbit a = TameOrbit.mk U (fun x => η.1 x)) :
    N.frame.LiftsFullLevel k (M.principalFullLevel k hU level hη) := by
  refine ⟨N.frame_isIntegral, fun i => ?_⟩
  rw [N.frame_levelReductionEquiv]
  exact M.principalFullLevel_fibreTuple k hU level hη i

#print axioms NormalizedPolarization.frame
#print axioms NormalizedPolarization.frame_apply_reference
#print axioms NormalizedPolarization.frame_isIntegral
#print axioms NormalizedPolarization.withAwayLevel
#print axioms NormalizedPolarization.withAwayLevelIso
#print axioms NormalizedPolarization.withAwayLevel_orbit
#print axioms NormalizedPolarization.frame_levelReductionEquiv
#print axioms NormalizedPolarization.frame_liftsPrincipalFullLevel

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization
