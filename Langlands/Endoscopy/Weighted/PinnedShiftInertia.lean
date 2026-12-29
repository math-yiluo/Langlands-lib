import Langlands.Endoscopy.Weighted.PinnedFullTransfer
import Langlands.Endoscopy.Weighted.DiagramIntegralChamberProof
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.Endoscopy.Weighted.LeviFaceCocharacters
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Inertia of the shifted Levi from the integral centralizer model -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w' a b d s
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open LocalGalois LocalGalois.Separable LocalDuality Nonstandard

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- One maximal torus split over the inertia fixed field suffices to
annihilate inertia on the based datum for any pinning. -/
theorem DiagramPinned.inertia_star_of_maximal {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    (m : DiagramPinned F (SeparableClosure F))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ m.group)
    (hm : IsMaximalTorus t)
    (ht : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T.toGrp))
    (σ : Gal(SeparableClosure F/F)) (hσ : σ ∈ separableInertia F) :
    (pinningStar m.pin σ).val = 1 := by
  have hG := IsConnectedReductive.of_fieldExtension (K := SeparableClosure F) m.pin.isConnectedReductive
  let d := GaloisPinningData.ofSplittingField hG T t hm (SeparableClosure F)
    (GaloisPinningData.isSplitTorus_separableClosure T hm.1)
  let n : DiagramPinned F (SeparableClosure F) := { group := m.group, pin := d }
  have hn : (d.starAction σ).val = 1 := n.inertia_star ht σ hσ
  obtain ⟨_, _, e, _, _, _, he⟩ := StarActionIndependence.starActionIndependence F
    (SeparableClosure F) m.group m.pin d
  have eq := he σ
  rw [hn] at eq
  apply RootPairing.Equiv.weightHom_injective m.pin.rootDatum
  apply LinearEquiv.ext
  intro x
  apply e.weightEquiv.injective
  exact congrArg (fun f => f.weightEquiv x) eq

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace PinnedLevi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Q : InducedRegular.{a,b,d,0,w',0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {V : TwistedUnit Q.R.space} {T : TwistedLeviModel B U m} {E : TwistChart U V}
  {n : ℕ} {J : Type s} {q : Q.L.rows.regular}
  (I : PinnedLevi T E) (K : PinnedField T) (S : SurvivingClasses Q q (fun _ : Fin n => J)) (y : Fin n)

open Nonstandard GeometricLie StableOrbit LocalDuality

namespace ExponentialPosition
variable {I K S y} (A : ExponentialPosition I K S y)
open FixedLeviCentralizerProof

/-- The model torus in the shifted Levi, transported along the lower isomorphism. -/
def modelEmbedding : A.C.torus.toGrp ⟶ A.shift.n.group := A.L.tR ≫ A.low.inv

theorem modelEmbedding_maximal : IsMaximalTorus A.modelEmbedding := by
  have hD := A.C.isConnectedReductive
  have : Smooth A.P.D.X.hom := hD.smooth
  have hpar := isParabolicSubgroup_of_relative hD A.L.isParabolic
  have hclosed : IsClosedSubgroup (A.L.l ≫ A.L.p) :=
    A.L.isLevi.isClosedSubgroup.comp hpar.isClosedSubgroup
  have hmax : IsMaximalTorus A.L.tR :=
    IsMaximalTorus.of_comp hclosed (by rw [A.L.torus]; exact A.C.maximal.1)
  exact hmax.comp_iso A.low.symm

/-- The integral chamber theorem gives a splitting for the model torus,
which suffices to compute the based inertia action. -/
theorem shiftedStar (σ : Gal(SeparableClosure F/F)) (hσ : σ ∈ separableInertia F) :
    (pinningStar A.shift.n.pin σ).val = 1 := by
  have hs := (diagramIntegralChamber A.C.model A.C.reductive A.C.torus A.C.t A.C.torusModel
    A.C.maximal A.C.torusReductive ⟨A.C.torusIntegral⟩).2.1
  exact A.shift.n.inertia_star_of_maximal _ A.modelEmbedding_maximal hs σ hσ

theorem shifted_split (hc : A.shift.n.RationalChamber) : A.shift.n.UnramifiedTorus :=
  (A.shift.n.unramified_iff hc).mpr A.shiftedStar

/-- Only the based action, not the ordinary action on the chosen shifted
torus, enters the transport of the central directions. -/
theorem center_inertia (σ : Gal(SeparableClosure F/F)) (hσ : σ ∈ separableInertia F)
    (z : DiagramCenter ℚ A.shift.g.datum) : A.shift.g.centralStar σ z = z := by
  have hi : Function.Injective A.shift.D.center := by
    intro u v huv
    apply Subtype.ext
    apply A.shift.D.inner.injective
    rw [← A.shift.D.central, ← A.shift.D.central, huv]
  apply DiagramCentersProof.baseChange_injective ℚ A.shift.D.center hi
  exact (DiagramLieCoverLattice.baseChange_comm (f := A.shift.D.center)
    (g := diagramCenterAction A.shift.g.datum (pinningStar A.shift.g.pin σ).val)
    (h := diagramCenterAction A.shift.n.datum (pinningStar A.shift.n.pin σ).val)
    (k := A.shift.D.center) (A.shift.D.star σ) z).trans
      (A.shift.n.centralStar_eq_id σ (A.shiftedStar σ hσ) _)

theorem barred_iff (hc : A.shift.m.RationalChamber) :
    (∃ σ ∈ separableInertia F, (pinningStar A.shift.h.pin σ).val ≠ 1) ↔
      ¬ A.shift.m.UnramifiedTorus := by
  rw [A.shift.m.unramified_iff hc]
  constructor
  · rintro ⟨σ, hσ, hn⟩ h
    exact hn ((A.shift.L.star_eq_one_iff σ).mp (h σ hσ)).1
  · intro h
    by_contra! he
    exact h fun σ hσ => (A.shift.L.star_eq_one_iff σ).mpr ⟨he σ hσ, A.center_inertia σ hσ⟩

namespace FullTransfer
variable {A} (R : A.FullTransfer)

theorem detects (hc : A.shift.m.RationalChamber) (hr : ¬ A.shift.m.UnramifiedTorus)
    (hm : R.chart.target.NeutralRoots) : R.chart.multiplier A.V₁ R.integral ≠ 1 :=
  R.chart.detects A.V₁ R.integral hm ((A.barred_iff hc).mpr hr)

variable [Fintype J]

set_option maxHeartbeats 4800000 in
theorem zero_of_inertia (A₁ : ∀ y, ExponentialPosition I K S y) (R₁ : ∀ y, (A₁ y).FullTransfer)
    (hc : ∀ y, (A₁ y).shift.m.RationalChamber)
    (hr : ∀ y, ¬ (A₁ y).shift.m.UnramifiedTorus) (hm : ∀ y, (R₁ y).chart.target.NeutralRoots)
    (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy) :
    (Q.sums q).transferred = 0 := by
  have can (y : Fin n) : ((R₁ y).presentation W hn).Ramified :=
    ((R₁ y).coordinates W hn).ramified_of_transformation
      ((R₁ y).chart.ramified_of_neutral (A₁ y).V₁ (R₁ y).integral (hm y)
        (((A₁ y).barred_iff (hc y)).mpr (hr y)) (R₁ y).face)
  obtain ⟨_, _, U₁, hU, hz⟩ := TwistPresentation.cancellation
    (fun y => (R₁ y).presentation W hn) can
  exact (LieDescentRow.sum_eq U₁ hU).trans
    (Finset.sum_eq_zero fun i _ => (U₁ i).value_zero (hz i))

end FullTransfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
