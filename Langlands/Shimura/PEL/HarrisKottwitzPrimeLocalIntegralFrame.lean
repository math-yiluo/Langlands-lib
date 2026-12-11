import Langlands.AbelianScheme.PolarizedFiniteLevel.FullLevel
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalSourceResidues

/-! # Integral lifts of finite Harris level markings -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index primeToIntegralFiniteAdeleModule toRational)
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
    {a : HarrisGeometricPoint S} (η : X.AwayFrame hAway compatibility a)

local notation "T" => Over.mk a.hom
local notation "Away" => (fun k : ℕ => Nat.Coprime k p)
local notation "g" => (Module.finrank ℚ E * n ^ 2)
local notation "Bₚ" => CoefficientExtension.of (R := PrimeLocalIntegers p) X.abelian
local notation "awayId" => Tate.rationalIso (A := X.abelian) (B := X.abelian) T Away
  (Functor.mapIso (primeToPRationalization p S) (Iso.refl Bₚ))

omit [QuasiSeparatedSpace S] [Dat.ReferenceLattice] in
private theorem awayId_eq : awayId = LinearEquiv.refl ℚ (X.AwayTate a) := by
  rw [Functor.mapIso_refl]
  exact Tate.rationalIso_refl T Away

/-- An integral frame identifies the reference lattice with the actual away
Tate lattice and its Weil form with respect to an integral basis of the twist. -/
def IsIntegral : Prop :=
  (∀ w : X.AwayTate a, w ∈ η.lattice ↔ ∃ x : Tate.AwayAt X.abelian a.hom p,
    toRational X.abelian.toGrp T Away x = w) ∧ η.TwistNormalizes 1

/-- An integral frame is already realized by the abelian scheme with the
identity as its localized isomorphism. -/
def integralRealization (hint : η.IsIntegral) : η.LatticeRealization where
  abelian := X.abelian
  iso := Iso.refl _
  mem_iff w := by
    change w ∈ η.lattice ↔ ∃ x : Tate.AwayAt X.abelian a.hom p,
      awayId (toRational X.abelian.toGrp T Away x) = w
    rw [awayId_eq]
    exact hint.1 w

@[simp] theorem integralRealization_referenceLatticeEquiv (hint : η.IsIntegral)
    (x : Dat.awayReferenceLattice) :
    toRational X.abelian.toGrp T Away ((η.integralRealization hint).referenceLatticeEquiv x) =
      η.1 x := by
  have hx := (η.integralRealization hint).referenceLatticeEquiv_apply x
  change awayId
      (toRational X.abelian.toGrp T Away ((η.integralRealization hint).referenceLatticeEquiv x)) =
    η.1 x at hx
  rwa [awayId_eq] at hx

/-- An integral lift of the ordinary full level has the prescribed ordered
reductions in the geometric torsion group. -/
def LiftsFullLevel (k : Index Away) (F : FullLevel X.abelian g k.val) : Prop :=
  ∃ hint : η.IsIntegral, ∀ i,
    fibreTuple F.sections a.hom i =
      (η.integralRealization hint).levelReductionEquiv k
        ((Dat.orderedAwayReferenceResidueCoordinates hAway k).symm (Pi.single i 1))

/-- The integral lifts of an ordered full level determine a unique principal
congruence orbit, even when the geometric marking admits several lifts. -/
theorem orbit_eq_of_liftsFullLevel {ξ : X.AwayFrame hAway compatibility a}
    (k : Index Away) {U : TameLevel D p}
    (hU : U.subgroup = Dat.awayPrincipalCongruence k.val)
    {F : FullLevel X.abelian g k.val}
    (hη : η.LiftsFullLevel k F) (hξ : ξ.LiftsFullLevel k F) :
    TameOrbit.mk U (fun x => η.1 x) = TameOrbit.mk U (fun x => ξ.1 x) := by
  obtain ⟨hintη, hmarkη⟩ := hη
  obtain ⟨hintξ, hmarkξ⟩ := hξ
  let := primeToIntegralFiniteAdeleModule X.abelian.toGrp T hAway
  have hΛ : ξ.lattice = η.lattice := by
    apply Submodule.ext
    intro w
    exact (hintξ.1 w).trans (hintη.1 w).symm
  let M := η.integralRealization hintη
  let N := ξ.integralRealization hintξ
  apply (M.levelReduction_eq_iff_orbit hΛ k hU).mp
  change M.levelReduction k = N.levelReduction k
  let coords := Dat.orderedAwayReferenceResidueCoordinates hAway k
  let toLinear (e : Dat.awayReferenceResidue k.val ≃+
      GroupScheme.Tate.Level X.abelian.toGrp T k.val) :
      (Fin (2 * g) → ZMod k.val) →ₗ[ZMod k.val]
        GroupScheme.Tate.Level X.abelian.toGrp T k.val :=
    { (coords.symm.trans e).toAddMonoidHom with
      map_smul' := ZMod.map_smul (coords.symm.trans e).toAddMonoidHom }
  have he : toLinear (M.levelReductionEquiv k) = toLinear (N.levelReductionEquiv k) := by
    apply (Pi.basisFun (ZMod k.val) (Fin (2 * g))).ext
    intro i
    rw [Pi.basisFun_apply]
    exact (hmarkη i).symm.trans (hmarkξ i)
  apply AddMonoidHom.ext
  intro x
  have hx := DFunLike.congr_fun he (coords (QuotientAddGroup.mk x))
  change M.levelReductionEquiv k (coords.symm (coords (QuotientAddGroup.mk x))) =
    N.levelReductionEquiv k (coords.symm (coords (QuotientAddGroup.mk x))) at hx
  rwa [AddEquiv.symm_apply_apply, M.levelReductionEquiv_mk, N.levelReductionEquiv_mk] at hx

#print axioms awayId_eq
#print axioms IsIntegral
#print axioms integralRealization
#print axioms integralRealization_referenceLatticeEquiv
#print axioms LiftsFullLevel
#print axioms orbit_eq_of_liftsFullLevel

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame
