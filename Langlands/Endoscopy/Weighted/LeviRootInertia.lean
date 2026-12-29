import Langlands.Endoscopy.Weighted.LeviInertiaCalibration
import Langlands.Endoscopy.Weighted.ReferenceWeilInertia
import Langlands.Endoscopy.Weighted.DiagramReferenceGenerators

/-! # Reference inertia from absolute rank one maps -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory groupCohomology
open WeylCup RootSigns DiagramTransferRoots DiagramTransferRoots.Placement

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {R : MatchedRoots F} [Normal F R.K] [Algebra R.K (SeparableClosure F)]
  [IsScalarTower F R.K (SeparableClosure F)] [Fintype R.D.I] [Fintype R.G.I]
  (E : MatchedPinning R) {M₂ : Type} [CommGroup M₂] [MulDistribMulAction E.W M₂]
  (ι₂ : H2 (Rep.ofMulDistribMulAction E.W M₂) →+ Additive ℂˣ)


local notation "Ω" => SeparableClosure F
namespace WallPinning
variable {E ι₂} (D : E.WallPinning ι₂)

attribute [local instance] WallPinning.grp WallPinning.gM WallPinning.gN WallPinning.gM'
  WallPinning.gN' WallPinning.gA WallPinning.gB WallPinning.gF WallPinning.coeff

open LocalGalois LocalGalois.Separable ValuativeRel CharZeroLocalField
open WeylCup.AbsoluteTorus Multiplicative
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F
local notation "I₀" => Gal(SeparableClosure F/inertiaFixedField F)
set_option maxHeartbeats 4600000
set_option maxRecDepth 6500

open scoped MatrixGroups
attribute [local instance] WallPinning.g₁ WallPinning.g₂ WallPinning.g₃ WallPinning.g₄
  WallPinning.act₁ WallPinning.act₃ WallPinning.finite

/-- The chosen sections use products of inversion length on the four
absolute systems. -/
structure Lengths : Prop where
  outer : D.geom.outer.InversionLength
  inner : D.geom.inner.InversionLength
  first : D.dual.outer.InversionLength
  second : D.dual.inner.InversionLength

namespace Lengths
variable {D} (t : D.Lengths)
include t

theorem geometric (w : E.W) : D.pair.geom.n w = 1 ∧ D.pair.geom.m w = 1 :=
  ⟨D.geom.p.reference D.L t.outer w, D.geom.q.reference D.L t.inner w⟩

theorem complex (w : E.W) : D.pair.dual.n w = 1 ∧ D.pair.dual.m w = 1 :=
  ⟨D.dual.p.reference D.L t.first w, D.dual.q.reference D.L t.second w⟩

end Lengths

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- Root subgroup coordinates for the two reference actions. The
geometric frame is read from a separable-closure point. -/
structure RootInertia where
  weil : IsWeilProjection D.p
  lengths : D.Lengths
  G : GroupScheme (Spec (CommRingCat.of F))
  red : IsConnectedReductive G
  point : G.affinePoints 𝔸
  read : G.affinePoints 𝔸 → D.pair.geom.J
  origin : read point = D.pair.geom.g
  act : ∀ w x, read (D.p w • x) = D.pair.geom.σ w • read x
  weights : D.periods.geo.Weights R.D.base.flip
  left : R.D.base.flip.support → SL(2,Ω) →* D.pair.geom.J
  diagonal : ∀ k t, left k (FoldedLift.diagonal t) = D.pair.geom.j (D.periods.geo.coroot k.val t)
  geom : ∀ w, D.p w ∈ separableInertia F → ∀ k,
    WordFrame.OnRootGroups (left k) (D.pair.geom.σ w) (D.p w).toRingEquiv.toRingHom
  right : R.D.base.support → SL(2,ℂ) →* D.pair.dual.J
  generate : Subgroup.closure (Set.range (fun x : R.D.base.support × SL(2,ℂ) =>
    right x.1 x.2)) = ⊤
  dual : ∀ w, D.p w ∈ separableInertia F → ∀ k,
    WordFrame.OnRootGroups (right k) (D.pair.dual.σ w) (RingHom.id ℂ)
  cover : ∀ w (k : R.D.base.support) t,
    D.dualCover.π (D.pair.Y.act₀ w (D.periods.dual.coroot k.val t)) =
      D.pair.Y.act₁ w (D.dualCover.π (D.periods.dual.coroot k.val t))
  logs : LogScalars D.w₂

namespace RootInertia
variable {D} (c : D.RootInertia)

theorem mem (g : I₀) : D.p (c.weil.j g) ∈ separableInertia F := by
  rw [c.weil.projected,← fixingSubgroup_inertiaFixedField,IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact g.commutes ⟨x,hx⟩

theorem lc : IsLocallyConstant (fun g : I₀ => D.pair.geom.σ (c.weil.j g) • D.pair.geom.g) := by
  simpa only [c.act,c.origin] using c.weil.point c.red c.read c.point

theorem simple (g : I₀) (k : R.D.base.flip.support) (t : Ωˣ) :
    D.pair.geom.σ (c.weil.j g) • D.pair.geom.j (D.periods.geo.coroot k.val t) =
      D.pair.geom.j (D.periods.geo.coroot k.val (Units.map g.toMonoidHom t)) := by
  rw [← c.diagonal,← c.diagonal,(c.geom _ (c.mem g) k).diagonal,c.weil.projected]
  rfl

def inertia : D.InertiaData where
  degree := c.weil.degree
  φ := c.weil.φ
  lift := c.weil.lift
  j := c.weil.j
  proj := c.weil.projected
  range := c.weil.range
  outer g := (c.lengths.geometric (c.weil.j g)).1
  inner g := (c.lengths.geometric (c.weil.j g)).2
  lc := c.lc
  weights := c.weights
  simple := c.simple
  first g := (c.lengths.complex (c.weil.j g)).1
  second g := (c.lengths.complex (c.weil.j g)).2
  trivial g := WordFrame.trivial_of_generators c.right c.generate _ (c.dual _ (c.mem g))
  cover := D.dualCover.equivariant_of_simple (Q := R.D.datum.flip) R.D.base c.cover
  logs := c.logs

include c in
theorem normalized : E.relative = 1 := c.inertia.normalized

end RootInertia
end WallPinning
end Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
