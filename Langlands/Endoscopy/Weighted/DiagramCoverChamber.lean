import Langlands.Endoscopy.Weighted.PinnedBarredDescent
import Langlands.Endoscopy.Weighted.DiagramForwardShiftRestrictionProof
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Adjoint.QuasiSplitProof
import Langlands.GroupScheme.CentralIsogeny.QuasiSplitLift
import Langlands.GroupScheme.CentralSurjection.DerivedMap

/-! # Rational chambers and quasi-splitness on the barred covers -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme LocalDuality DiagramForwardShiftRestrictionProof

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Cover
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {v g : DiagramPinned F K} {f : v.group ⟶ g.group}
  {e : v.datum.Y →ₗ[ℤ] g.datum.Y} {i : v.datum.I ≃ g.datum.I}
  (c : IsDiagramLieCover v.pin g.pin f e i)

local notation "B" => GroupScheme.baseChange (algebraBaseMap F K)

include c in
theorem DiagramPinned.galois_cover (σ : K ≃ₐ[F] K) (y : v.datum.Y) :
    (g.pin.galoisAction σ).coweightEquiv (e y) = e ((v.pin.galoisAction σ).coweightEquiv y) := by
  have h (u : v.datum.Y) : CommGroupScheme.groupHom (e u) ≫ g.pin.toSplitPinning.inclusion =
      (CommGroupScheme.groupHom u ≫ v.pin.toSplitPinning.inclusion) ≫ (B).map f := by
    rw [Category.assoc]
    exact (c.torus u).symm
  change cocharacterLattice.galoisRepresentation F K g.pin.torus σ⁻¹ (e y) =
    e (cocharacterLattice.galoisRepresentation F K v.pin.torus σ⁻¹ y)
  apply detect g
  rw [transport_inclusion, h, transportCocharacter_naturality, h, transport_inclusion]

include c in
/-- The ordinary and pinned actions agree upstairs if they agree downstairs. -/
theorem DiagramPinned.chamber_cover (he : Function.Injective e) (hg : g.RationalChamber) :
    v.RationalChamber := by
  intro σ
  apply RootPairing.Equiv.coweightHom_injective
  apply congrArg MulOpposite.op
  apply LinearEquiv.ext
  intro y
  apply he
  rw [← DiagramPinned.galois_cover c, hg]
  apply (pinningStar g.pin σ).val.coweightEquiv.symm.injective
  exact ((pinningStar g.pin σ).val.coweightEquiv.symm_apply_apply (e y)).trans
    ((congrArg e ((pinningStar v.pin σ).val.coweightEquiv.symm_apply_apply y)).symm.trans
      (c.star σ _))

include c in
/-- Pass through the adjoint quotient so that both lifts are central isogenies. -/
theorem DiagramPinned.quasiSplit_cover (hg : IsQuasiSplit g.group) : IsQuasiSplit v.group := by
  obtain ⟨D, d, π, hc, -⟩ := c.cover
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence F g.group hg.isConnectedReductive
  have hA := adjointQuotientQuasiSplitStatement F _ A q hq hg
  have hperf := semisimplePerfect F A hq.isAdjoint.isSemisimple
  have hid : IsDerivedSubgroup (𝟙 A) :=
    ⟨(derivedSubgroup_total_admissible A).1, (SubgroupFunctor.range_id A).trans hperf.symm⟩
  have := hq.surjective
  have hd := hc.isDerivedSubgroup.isCentralIsogeny_map hid q hg.isConnectedReductive
    hA.isConnectedReductive hq.kernelCenter.isCentral
  have hπ := hc.isSimplyConnectedCover
  exact centralIsogenyQuasiSplitLift F _ D π hπ.isCentralIsogeny
    hπ.isSimplyConnected.isSemisimple.isConnectedReductive
    (centralIsogenyQuasiSplitLift F D A _ hd hπ.isSemisimple.isConnectedReductive hA)

variable {s a h b : DiagramPinned F K} {L : DiagramLieData s a h b g}

theorem DiagramParabolicLift.upper_chamber (q : DiagramParabolicLift L v)
    (hg : g.RationalChamber) : v.RationalChamber := by
  refine DiagramPinned.chamber_cover q.cover ?_ hg
  intro y z he
  apply q.e.symm.injective
  apply L.T.inj_f
  rw [← L.C.lift, ← L.C.lift]
  exact congrArg L.C.g he

end Cover
end Langlands.Endoscopy.Weighted

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace PinnedLevi
open Langlands.Geometry.Building TwistedConjugacy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

namespace GeometricTarget
open CentralProjection Nonstandard RationalLie

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular)

open DiagramOriginalDirection
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

variable {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified C.O ε} {z : Base J Q}

/-- Assemble the charts from the quasi-split barred endoscopic group,
using the rational chamber on the barred ambient group. -/
def BarredCharts.ofQuasiSplit {s : (firstPin Q).rootDatum.Base}
    {t : z.direction.secondPin.rootDatum.Base} (barred : z.direction.Barred t)
    {c h b₀ v₀ : DiagramPinned F Ω}
    (lie : DiagramLieData (sourcePinned Q s) c h b₀ barred.group)
    (coord : lie.D.Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj D.T))
    (action : ∀ x, coord (diagramTwist (D := lie.D) lie.T.θ x) =
      diagramPush ((𝔹).map D.α.asIso.hom) (coord x))
    (fixed : ∀ u : barred.group.datum.Y, (actualReference Q s coord lie.T.θ action).fixed Q
      (barred.comparison.e.coweightEquiv u) = lie.C.g u)
    (projection : (actualReference Q s coord lie.T.θ action).projection = lie.T.π)
    (borel : DiagramOriginalBorel T (actualReference Q s coord lie.T.θ action))
    (parabolic : DiagramParabolicLift lie v₀) (hq : IsQuasiSplit h.group)
    (regular : DiagramReferenceRegular lie (actualReference Q s coord lie.T.θ action)
      Q.coordinate.ν (W.point (P.L.q j.val))) : W.BarredCharts j z :=
  ⟨s, t, barred, c, h, b₀, v₀, lie, coord, action, fixed, projection, borel, parabolic,
    parabolic.upper_chamber barred.chamber, DiagramPinned.quasiSplit_cover lie.secondCover hq,
    regular⟩

end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
