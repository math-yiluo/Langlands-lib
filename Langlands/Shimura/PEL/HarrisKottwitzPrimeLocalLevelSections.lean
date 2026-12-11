import Langlands.AbelianScheme.Tate.GlobalTorsionSections
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalLevelPath

/-! # Torsion sections of a realized principal Harris level -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index)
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
    [ConnectedSpace S] [IsLocallyNoetherian S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a b : HarrisGeometricPoint S} {η : X.AwayFrame hAway compatibility a}
    (M : η.LatticeRealization)
    {U : TameLevel D p}
    (k : Index (fun m : ℕ => Nat.Coprime m p))
    (hU : U.subgroup = Dat.awayPrincipalCongruence k.val)
    (level : X.AwayLevel hAway compatibility U)
    (hη : level.orbit a = TameOrbit.mk U (fun x => η.1 x))

local notation "B" => M.abelian
local notation "levelEquiv" =>
  Tate.levelSectionsEquiv a.hom a.finiteFibers torsionFiniteEtale B k.val k.property.1
    (awayIndex_isUnit s k)

include hU level hη in
private theorem levelReductionEquiv_mem_fixed (v : Dat.awayReferenceResidue k.val) :
    M.levelReductionEquiv k v ∈
      Tate.fixedLevel a.hom a.finiteFibers torsionFiniteEtale B k.val k.property.1
        (awayIndex_isUnit s k) := by
  induction v using QuotientAddGroup.induction_on with
  | H x =>
    exact fun g => M.levelReduction_fixed k hU level hη g x

/-- The marking of the realized principal level as global torsion sections. -/
def principalSections : Dat.awayReferenceResidue k.val →+
    GroupScheme.Tate.Level (B).toGrp (Over.mk (𝟙 S)) k.val :=
  (levelEquiv).symm.toAddMonoidHom.comp
    ((M.levelReductionEquiv k).toAddMonoidHom.codRestrict _
      (M.levelReductionEquiv_mem_fixed k hU level hη))

@[simp] theorem principalSections_restrict (v : Dat.awayReferenceResidue k.val) :
    GroupScheme.Tate.levelRestrict (B).toGrp (Tate.basePoint a.hom) k.val
      (M.principalSections k hU level hη v) = M.levelReductionEquiv k v :=
  Tate.levelSectionsEquiv_symm_restrict a.hom a.finiteFibers torsionFiniteEtale B k.val
    k.property.1 (awayIndex_isUnit s k) _

/-- Evaluation at the endpoint is the reduction of any representative there. -/
theorem principalSections_restrict_alongPath
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers)
    (ξ : X.AwayFrame hAway compatibility b)
    (hξ : level.orbit b = TameOrbit.mk U (fun x => ξ.1 x))
    (v : Dat.awayReferenceResidue k.val) :
    let hStab := fun g (hg : g ∈ U.subgroup) =>
      ((Dat.mem_awayPrincipalCongruence k.val g).mp (hU ▸ hg)).1
    GroupScheme.Tate.levelRestrict (B).toGrp (Tate.basePoint b.hom) k.val
      (M.principalSections k hU level hη v) =
        (M.alongPath ξ level hη hξ hStab γ).levelReductionEquiv k v := by
  intro hStab
  rw [Tate.levelRestrict_alongPath a.hom a.finiteFibers torsionFiniteEtale B k.val
    k.property.1 (awayIndex_isUnit s k) γ, M.principalSections_restrict]
  induction v using QuotientAddGroup.induction_on with
  | H x =>
    rw [M.levelReductionEquiv_mk, levelReductionEquiv_mk]
    exact (M.levelReduction_alongPath k hU γ level ξ hη hξ x).symm

#print axioms levelReductionEquiv_mem_fixed
#print axioms principalSections
#print axioms principalSections_restrict
#print axioms principalSections_restrict_alongPath

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization
