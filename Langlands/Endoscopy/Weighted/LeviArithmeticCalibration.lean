import Langlands.Endoscopy.Weighted.LeviArithmeticPinning
import Langlands.Endoscopy.Weighted.ReferenceIntegralFrame

/-! # Integral calibration and transport of the arithmetic pinning -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory groupCohomology
open WeylCup RootSigns DiagramTransferRoots DiagramTransferRoots.Placement

set_option maxHeartbeats 4600000
set_option maxRecDepth 7000
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {R : MatchedRoots F} [Normal F R.K] [Algebra R.K (SeparableClosure F)]
  [IsScalarTower F R.K (SeparableClosure F)] [Fintype R.D.I] [Fintype R.G.I]
  (E : MatchedPinning R) [MulDistribMulAction E.W (SeparableClosure F)ˣ]

local notation "Ω" => SeparableClosure F

namespace ArithmeticPinning
variable {E} (D : E.ArithmeticPinning)
open WeylCup.AbsoluteTorus
attribute [local instance] ArithmeticPinning.grp ArithmeticPinning.gM ArithmeticPinning.gN ArithmeticPinning.gM'
  ArithmeticPinning.gN' ArithmeticPinning.gA ArithmeticPinning.gB ArithmeticPinning.gF ArithmeticPinning.coeff

/-- The absolute coordinates for exactly the reference cup in `pair`. -/
def periods : PeriodChart R.D.datum D.pair.E D.tori.χ₀ := by
  let C : PeriodChart R.D.datum D.E₂ D.tori.χ₀ := {
    geo := D.tori.geo, logs := D.tori.logs, dual := D.tori.duals
    g := D.tori.g, l := D.tori.l, ex := D.tori.ex, ev := D.tori.ev }
  exact C.restrictTo D.L.j D.base

def dualCover : D.periods.dual.Cover := D.tori.u.restrictTo D.L.j

attribute [local instance] ArithmeticPinning.g₁ ArithmeticPinning.g₂ ArithmeticPinning.g₃ ArithmeticPinning.g₄
  ArithmeticPinning.act₁ ArithmeticPinning.act₃ ArithmeticPinning.finite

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

/-- A single reference with integral geometric lift and split dual inertia. -/
structure IntegralReference where
  lengths : D.Lengths
  coord : PhaseCoordinates D.w₂
  character : D.tori.χ₀ coord.period = MonoidHom.id Ωˣ
  chart : WordPair.IntegralChart D.periods R.D.base
  lift : chart.Lift D.weil
  dual : WordPair.DualInertia D.weil D.periods R.D.base
  weights : D.periods.dual.Weights R.D.base

namespace IntegralReference
variable {D} (r : D.IntegralReference)
include r

theorem scalar : D.scalar = 1 :=
  r.lift.scalar r.dual r.lengths.geometric r.lengths.complex r.coord r.character r.weights
    D.action D.raw

theorem relative : E.relative = 1 := by rw [D.relative,r.scalar,inv_one,Units.val_one]

end IntegralReference

variable {R₀ : MatchedRoots F} [Normal F R₀.K] [Algebra R₀.K (SeparableClosure F)]
  [IsScalarTower F R₀.K (SeparableClosure F)] [Fintype R₀.D.I] [Fintype R₀.G.I]
  {E₀ : MatchedPinning R₀} [MulDistribMulAction E₀.W (SeparableClosure F)ˣ]
  (D₀ : E₀.ArithmeticPinning)

/-- The identification of the Weil groups is the one over the absolute Galois group. -/
def reindex : E₀.W →* E.W := (D₀.weil.equiv.trans D.weil.equiv.symm).toMonoidHom

theorem projection (g : E₀.W) : D.p (D.reindex D₀ g) = D₀.p g := by
  rw [← D.weil.projection,← D₀.weil.projection]
  exact congrArg _ (D.weil.equiv.apply_symm_apply (D₀.weil.equiv g))

theorem coefficients (g : E₀.W) (a : Ωˣ) : D.reindex D₀ g • a = g • a := by
  rw [← D.action,← D₀.action,D.projection]

/-- Identify two pinnings on the based root lattices and their rank one maps. -/
structure Calibration where
  coord : PhaseCoordinates D.w₂
  coord₀ : PhaseCoordinates D₀.w₂
  period : D.tori.χ₀ coord.period = D₀.tori.χ₀ coord₀.period
  lattice : LatticeMap R.D.datum R₀.D.datum
  geo : (D.pair.geom.restrictTo (D.reindex D₀)).BasedMap D₀.pair.geom lattice R.D.base.flip
    (D.periods.g.restrictTo (D.reindex D₀)) D₀.periods.g
  dual : D₀.pair.dual.BasedMap (D.pair.dual.restrictTo (D.reindex D₀)) lattice.dual R₀.D.base
    D₀.dualCover (D.dualCover.restrictTo (D.reindex D₀))
  geoWeights : D.periods.geo.Weights R.D.base.flip
  dualWeights : D₀.periods.dual.Weights R₀.D.base

namespace Calibration
variable {D D₀} (c : D.Calibration D₀)

def common : PeriodChart R₀.D.datum D₀.pair.E D.tori.χ₀ :=
  D₀.periods.parameter (c.coord.change c.coord₀) (c.coord.exponential c.coord₀)
    (c.coord.character c.coord₀ c.period)

def frames : WordPair.FrameMove (P := D.pair.reindex (D.reindex D₀) (D.coefficients D₀) 0)
    (D.periods.restrictTo (D.reindex D₀) (D.coefficients D₀)) c.common where
  lattice := c.lattice
  b := R.D.base.flip
  b' := R₀.D.base
  cover := D.dualCover.restrictTo (D.reindex D₀)
  cover' := D₀.dualCover
  geo := c.geo
  dual := c.dual
  geoWeights := c.geoWeights.restrictTo (D.reindex D₀)
  dualWeights := c.dualWeights
  logs := c.coord.logs
  regularG _ := trivial
  regularD _ := trivial
  regularL _ := trivial

def transport : WordPair.OverGalois D.p D₀.p D.pair D₀.pair where
  j := D.reindex D₀
  proj := D.projection D₀
  coeff := D.coefficients D₀
  move := c.frames.move

include c

theorem scalar : D.scalar = D₀.scalar :=
  c.transport.scalar_eq D.weil D₀.weil D.action D₀.action D.raw D₀.raw

theorem relative : E.relative = E₀.relative := by rw [D.relative,D₀.relative,c.scalar]

theorem normalized (r : D₀.IntegralReference) : E.relative = 1 := c.relative.trans r.relative

end Calibration
end ArithmeticPinning
end Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
