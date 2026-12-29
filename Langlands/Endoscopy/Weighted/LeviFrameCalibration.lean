import Langlands.Endoscopy.Weighted.DiagramFrameComparison
import Langlands.Endoscopy.Weighted.LeviReferencePeriods

/-! # Calibration of covering Levi pinnings with a common integral period -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Multiplicative LatticeExponential

variable {F F' : Type} [CommGroup F] [CommGroup F'] {w : F →* ℂˣ} {w' : F' →* ℂˣ}

/-- Identify the scalar exponential with the period-one phase. -/
structure PhaseCoordinates (w : F →* ℂˣ) where
  coord : F ≃* Multiplicative ℂ
  phase_eq : ∀ x, w x = phase.toMultiplicative (coord x)

namespace PhaseCoordinates
variable (c : PhaseCoordinates w) (c' : PhaseCoordinates w')

def logs : LogScalars w where
  coordinate := c.coord
  integral t h := LogScalars.standard.integral _ ((c.phase_eq t).symm.trans h)

def period : w.ker := by
  refine ⟨c.coord.symm (ofAdd 1),?_⟩
  rw [MonoidHom.mem_ker,c.phase_eq,MulEquiv.apply_symm_apply]
  apply Units.ext
  change Complex.exp (2 * Real.pi * Complex.I * 1) = 1
  rw [mul_one,Complex.exp_two_pi_mul_I]

theorem period_power (n : ℤ) : (c.coord (c.period ^ n).val).toAdd = (n : ℂ) := by
  change (c.coord ((c.coord.symm (ofAdd 1)) ^ n)).toAdd = _
  rw [map_zpow,MulEquiv.apply_symm_apply,toAdd_zpow,toAdd_ofAdd,zsmul_eq_mul,mul_one]

def change : F ≃* F' := c.coord.trans c'.coord.symm

theorem exponential (x : F) : w' (c.change c' x) = w x := by
  rw [c'.phase_eq,c.phase_eq,change,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]

/-- Agreement on the distinguished integral period suffices. -/
theorem character {A : Type*} [CommGroup A] {χ : w.ker →* A} {χ' : w'.ker →* A}
    (h : χ c.period = χ' c'.period) (t : w.ker) (u : w'.ker) (he : c.change c' t.val = u.val) :
    χ t = χ' u := by
  obtain ⟨n,hn⟩ := c.logs.integral _ t.property
  have ht : t = c.period ^ n := by
    apply Subtype.ext
    apply c.coord.injective
    apply toAdd.injective
    rw [c.period_power]
    exact hn
  have hu : u = c'.period ^ n := by
    apply Subtype.ext
    apply c'.coord.injective
    apply toAdd.injective
    rw [c'.period_power,← he,change,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
    exact hn
  rw [ht,hu,map_zpow,map_zpow,h]

end PhaseCoordinates
end Langlands.Endoscopy.Weighted.WeylCup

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
variable {R₀ : MatchedRoots F} [Normal F R₀.K] [Algebra R₀.K (SeparableClosure F)]
  [IsScalarTower F R₀.K (SeparableClosure F)] [Fintype R₀.D.I] [Fintype R₀.G.I]
  {E₀ : MatchedPinning R₀} [MulDistribMulAction E₀.W M₂]
  {ι₀ : H2 (Rep.ofMulDistribMulAction E₀.W M₂) →+ Additive ℂˣ}
  (D₀ : E₀.WallPinning ι₀)

open WeylCup.AbsoluteTorus
set_option maxHeartbeats 4800000
set_option maxRecDepth 7000

/-- Tests on the two sets of pinned rank one subgroups, using the bases
of the given root data. -/
structure FrameCalibration where
  map : E₀.W →* E.W
  coeff : ∀ g (z : M₂), map g • z = g • z
  invariant : WordPair.Preserves map ι₂ ι₀
  coord : PhaseCoordinates D.w₂
  coord₀ : PhaseCoordinates D₀.w₂
  period : D.tori.χ₀ coord.period = D₀.tori.χ₀ coord₀.period
  lattice : LatticeMap R.D.datum R₀.D.datum
  geo : (D.pair.geom.restrictTo map).BasedMap D₀.pair.geom lattice R.D.base.flip
    (D.periods.g.restrictTo map) D₀.periods.g
  dual : D₀.pair.dual.BasedMap (D.pair.dual.restrictTo map) lattice.dual R₀.D.base
    D₀.dualCover (D.dualCover.restrictTo map)
  geoWeights : D.periods.geo.Weights R.D.base.flip
  dualWeights : D₀.periods.dual.Weights R₀.D.base

namespace FrameCalibration
variable {D D₀} (c : D.FrameCalibration D₀)

def common : PeriodChart R₀.D.datum D₀.pair.E D.tori.χ₀ :=
  D.commonPeriods D₀ (c.coord.change c.coord₀) (c.coord.exponential c.coord₀)
    (c.coord.character c.coord₀ c.period)

def frames : WordPair.FrameMove (P := D.pair.reindex c.map c.coeff ι₀)
    (D.periods.restrictTo c.map c.coeff) c.common where
  lattice := c.lattice
  b := R.D.base.flip
  b' := R₀.D.base
  cover := D.dualCover.restrictTo c.map
  cover' := D₀.dualCover
  geo := c.geo
  dual := c.dual
  geoWeights := c.geoWeights.restrictTo c.map
  dualWeights := c.dualWeights
  logs := c.coord.logs
  regularG _ := trivial
  regularD _ := trivial
  regularL _ := trivial

def comparison : D.pair.Comparison D₀.pair :=
  WordPair.compareFrames (P := D.pair) (D' := D₀.pair) (C := D.periods) (C' := c.common)
    c.map c.coeff c.invariant c.frames

include c in
theorem relative : E.relative = E₀.relative := D.compare D₀ c.comparison

include c in
theorem normalized (d : E₀.UnramifiedData) : E.relative = 1 := c.relative.trans d.relative_one

end FrameCalibration
end WallPinning
end Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
