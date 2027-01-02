import Langlands.Endoscopy.Weighted.DiagramGeometricRoots
import Langlands.Endoscopy.Weighted.DiagramBarredReflection
import Langlands.Endoscopy.Weighted.PinnedNormGalois
import Langlands.Endoscopy.Weighted.PinnedFrameTangent
import Langlands.Endoscopy.Weighted.TorusExponentialProof

/-! # The geometric root calculation on a pinned frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct
namespace Langlands.Endoscopy.Weighted.DiagramFrame.PinTorus.OrbitMatch
open GroupScheme GaloisPointComparison CharZeroLocalField Nonstandard CentralProjection RealTorusSpace
open Langlands.Endoscopy.Weighted.Unramified
attribute [local instance] diagramTopology twistedLeviTopology DiagramFrame.affineH affineU
  DiagramOriginalDirection.finiteH
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F} {P : DiagramFrame D}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))} {I : DiagramJordan D gamma}
  {M a h b g : DiagramPinned F (SeparableClosure F)} {k : M.group ⟶ D.H}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {T : TwistedLeviModel B U m} {E : DiagramOriginalPinning T}
  {L : DiagramLieData M a h b g} {V : P.PinTorus I M k} (Q : V.OrbitMatch E L)
  (hb : L.T.θ.indexEquiv '' L.D.simple = L.D.simple)
local notation "Ω" => SeparableClosure F

/-- The fixed embedding lifts the centralizer reflections to the original datum. -/
def reflections (Q : V.OrbitMatch E L) (hb : L.T.θ.indexEquiv '' L.D.simple = L.D.simple) :
    DiagramReflectionLift L.C := by
  have hc : torusCentralizer (CommGroupScheme.groupHom Q.fixed.j ≫ E.pin.inclusion) =
      SubgroupFunctor.range E.pin.inclusion := by
    obtain ⟨y, hy⟩ := L.C.regular_fixed hb
    apply DiagramReflectionLift.centralizer E.pin Q.fixed.j y
    intro χ hχ
    obtain ⟨j, rfl⟩ : ∃ j, E.pin.rootDatum.root j = χ := by
      rw [← Set.mem_range, E.pin.isRootDatum.2.1]
      exact hχ
    obtain ⟨i, rfl⟩ := Q.coord.e.indexEquiv.surjective j
    rw [← E.pin.isRootDatum.1]
    change E.datum.datum.root' (Q.coord.e.indexEquiv i) (cocharacterMapInt Q.fixed.j y) ≠ 0
    rw [Q.fixed.coord, Q.coord.e.root'_coweightEquiv]
    exact hy i
  exact DiagramReflectionLift.ofGeometry L.C g.pin.toSplitPinning E.pin Q.fixed.k Q.fixed.j
    Q.fixed.square hc (1 : g.datum.datum.Aut) (RootPairing.Equiv.symm _ _ Q.coord.e)
    (fun y => (Q.fixed.coord y).symm)

variable {N : Type} [NormedField N] [Algebra F N] [Algebra N (SeparableClosure F)]
  [IsScalarTower F N (SeparableClosure F)] [IsGalois F N]
  {R : DiagramRootChart L.C (SeparableClosure F) P.U}
  {hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj P.U).toGrp}
  {A : P.Logarithm I} (d : Evaluations V A R hS) (hc : R.coord = V.coord)
  (lift : E.Lift) (hs : DiagramTwistedSupportStatement)

namespace Evaluations

def shift (d : Evaluations V A R hS) (hc : R.coord = V.coord) : (R.descend hS).RootShift A.u where
  torsion := d.torsion.value
  group := d.group.value
  order := d.order
  product := d.product hc

include Q hb lift hs

theorem centralizer : (d.shift hc).Centralizer V.values :=
  ⟨(Q.reflections hb).folding hb (Q.roots lift hs), Q.roots lift hs, d.torsion.image⟩

variable [CharZero N] (q : DiagramTransferRoots (R.descend hS))

theorem root (t : V.RegularTangent A L) (j : q.LieIndex) (w : DiagramCenter Ω g.datum) :
    algebraMap N Ω ((d.shift hc).lieValue A.Y (q.index j) : N) =
      diagramToralPoint g.datum Ω (diagramSecondCoordinates Ω L.C (t.s t.x, (t.z t.y).1, w))
        (g.datum.datum.root j.val) := by
  apply (d.centralizer Q hb hc lift hs).lieValue_split A.Y (q.represents j) t.split t.x t.y
  intro χ
  rw [← DiagramRootChart.extend_differential hS, R.descend_coord, hc]
  exact DFunLike.congr_fun t.coord χ

variable [FiniteDimensional F N] [IsUltrametricDist N] [CompleteSpace N]
  (hr : E.AmbientRegular gamma) (hN : Continuous (algebraMap F N))
  (hH : WaldspurgerGroupBound F D.H) (ho : 2 < residueChar F)

local instance : Fintype q.LieIndex := Fintype.ofFinite _

include hr hN hH ho

theorem corrected
    (ha : ∀ σ α, ∃ β, ∀ y, diagramRestriction L.C α (R.act σ y) = diagramRestriction L.C β y)
    (ht : ∀ i, TameRootCharacter (q.χ i))
    (hχ : ∀ i, ¬(R.descend hS).Symmetric i → ∀ z, z ≠ 0 → q.χ i z = 1) :
    correctedDeltaII q.factor d.group.value = ((d.shift hc).leading q : ℂ) *
      ∏ j : q.LieIndex, q.χ (q.index j)
        ((d.shift hc).lieValue A.Y (q.index j) / (q.b (q.index j)).val) := by
  have hu := hH.of_closedSubgroup P.maxU.2.1
  have hreg : ∀ i, (q.factor i).Regular ((d.shift hc).group i) :=
    d.regular Q lift hs hr q.s q.factor (fun _ => rfl)
  have hne := (d.shift hc).lieProduct_ne_zero q torusExponential hN hS hu ho
    A.nilpotent A.exponential hreg
  rw [(d.centralizer Q hb hc lift hs).product_eq q A.Y _ hχ hne]
  · exact (d.shift hc).corrected_eq q torusExponential hN hS hu ho A.nilpotent A.exponential ht
  · intro σ α
    obtain ⟨τ, rfl⟩ := DiagramPinned.restriction_surjective F N Ω σ
    rw [R.descend_act]
    exact ha τ α

end Evaluations
end Langlands.Endoscopy.Weighted.DiagramFrame.PinTorus.OrbitMatch
