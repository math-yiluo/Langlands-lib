import Langlands.AbelianScheme.PolarizedFiniteLevel.FullLevel
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricPathProof
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalLevelSections
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalSourceResidues

/-! # Ordered full level on a principal Harris lattice realization -/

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
    {a : HarrisGeometricPoint S} {η : X.AwayFrame hAway compatibility a}
    (M : η.LatticeRealization)
    {U : TameLevel D p}
    (k : Index (fun m : ℕ => Nat.Coprime m p))
    (hU : U.subgroup = Dat.awayPrincipalCongruence k.val)
    (level : X.AwayLevel hAway compatibility U)
    (hη : level.orbit a = TameOrbit.mk U (fun x => η.1 x))

local notation "g" => (Module.finrank ℚ E * n ^ 2)
local notation "B" => M.abelian
local notation "coords" => Dat.orderedAwayReferenceResidueCoordinates hAway k

/-- The ordered torsion sections of a principal Harris level form a full level
on its lattice realization. -/
def principalFullLevel : FullLevel B g k.val := by
  let c := (coords).symm
  refine ⟨fun i => M.principalSections k hU level hη (c (Pi.single i 1)), ?_⟩
  intro Ω _ _ t
  let ht : ∀ Y : Cover S, Finite (Fiber t Y) := geometricFiberFinite t
  obtain ⟨γ⟩ := geometricPathExists a.hom t a.finiteFibers ht
  let tr := Tate.levelTransport torsionFiniteEtale B k.val k.property.1 (awayIndex_isUnit s k) γ
  let e := (c.trans (M.levelReductionEquiv k)).trans tr
  let eLin : (Fin (2 * g) → ZMod k.val) ≃ₗ[ZMod k.val]
      GroupScheme.Tate.Level (B).toGrp (Over.mk t) k.val :=
    { e with map_smul' := ZMod.map_smul e.toAddMonoidHom }
  refine ⟨Module.Basis.ofEquivFun eLin.symm, fun i => ?_⟩
  have hb : (Module.Basis.ofEquivFun eLin.symm) i = eLin (Pi.single i 1) :=
    congrFun (Module.Basis.coe_ofEquivFun eLin.symm) i
  rw [hb]
  change tr (M.levelReductionEquiv k (c (Pi.single i 1))) =
    GroupScheme.Tate.levelRestrict (B).toGrp (Tate.basePoint t) k.val
      (M.principalSections k hU level hη (c (Pi.single i 1)))
  rw [Tate.levelRestrict_alongPath a.hom a.finiteFibers torsionFiniteEtale B k.val k.property.1
    (awayIndex_isUnit s k) γ, M.principalSections_restrict]

@[simp] theorem principalFullLevel_fibreTuple (i : Fin (2 * g)) :
    fibreTuple (M.principalFullLevel k hU level hη).sections a.hom i =
      M.levelReductionEquiv k ((coords).symm (Pi.single i 1)) :=
  M.principalSections_restrict k hU level hη _

#print axioms principalFullLevel
#print axioms principalFullLevel_fibreTuple

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization
