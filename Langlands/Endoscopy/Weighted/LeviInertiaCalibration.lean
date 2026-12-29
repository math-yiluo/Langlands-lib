import Langlands.Endoscopy.Weighted.ReferenceInertiaShift
import Langlands.Endoscopy.Weighted.LeviReferencePeriods
import Langlands.Endoscopy.Weighted.DiagramFrameAction
import Langlands.Endoscopy.Weighted.DiagramLogUniqueness

/-! # Direct normalization on a reference action split over inertia -/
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

/-- Inertial tests on the original four words. The geometric conjugator
may move under inertia. -/
structure InertiaData where
  degree : E.W →* Multiplicative ℤ
  φ : E.W
  lift : degree φ = ofAdd 1
  j : I₀ →* E.W
  proj : ∀ g, D.p (j g) = g.restrictScalars F
  range : ∀ i, degree i = 1 ↔ ∃ g, j g = i
  outer : ∀ g, D.pair.geom.n (j g) = 1
  inner : ∀ g, D.pair.geom.m (j g) = 1
  lc : IsLocallyConstant (fun g : I₀ => D.pair.geom.σ (j g) • D.pair.geom.g)
  weights : D.periods.geo.Weights R.D.base.flip
  simple : ∀ (g : I₀) (k : R.D.base.flip.support) t,
    D.pair.geom.σ (j g) • D.pair.geom.j (D.periods.geo.coroot k.val t) =
      D.pair.geom.j (D.periods.geo.coroot k.val (Units.map g.toMonoidHom t))
  first : ∀ g, D.pair.dual.n (j g) = 1
  second : ∀ g, D.pair.dual.m (j g) = 1
  trivial : ∀ g (x : D.pair.dual.J), D.pair.dual.σ (j g) • x = x
  cover : D.dualCover.Equivariant
  logs : LogScalars D.w₂

namespace InertiaData
variable {D} (c : D.InertiaData)

theorem locallyConstant : IsLocallyConstant (D.pair.x.1 ∘ c.j) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp c.lc g] with h he
  apply D.pair.geom.inj
  change D.pair.geom.j (D.pair.x.1 (c.j h)) = D.pair.geom.j (D.pair.x.1 (c.j g))
  change D.pair.geom.σ (c.j h) • D.pair.geom.g = D.pair.geom.σ (c.j g) • D.pair.geom.g at he
  rw [D.pair.geom.ratio,D.pair.geom.ratio,normalizerRatio,normalizerRatio,
    c.outer,c.inner,c.outer,c.inner,he]

theorem geometric_action (g : I₀) (k : R.D.base.flip.support) (t : Ωˣ) :
    D.pair.X.act₀ (c.j g) (D.periods.geo.coroot k.val t) =
      D.periods.geo.coroot k.val (Units.map g.toMonoidHom t) := by
  apply D.pair.geom.inj
  rw [D.pair.geom.action,c.outer,c.simple,inv_one,one_mul,mul_one]

theorem shift : ∃ u, ∀ i, c.degree i = 1 → (D.pair.x * D.pair.X.boundary u).1 i = 1 := by
  obtain ⟨u,hu⟩ := inertia_shift D.periods.g c.weights c.j c.geometric_action D.pair.hx c.locallyConstant
  refine ⟨u,fun i hi => ?_⟩
  obtain ⟨g,rfl⟩ := (c.range i).mp hi
  exact hu g

theorem parameter (g : I₀) : D.pair.z.1 (c.j g) = 1 := by
  apply D.pair.dual.inj
  rw [D.pair.dual.ratio,normalizerRatio,c.first,c.second,c.trivial,inv_one,one_mul,mul_one,
    mul_inv_cancel,map_one]

theorem dual₀ (g : I₀) (v : D.pair.R) : D.pair.Y.act₀ (c.j g) v = v := by
  apply D.pair.dual.inj
  rw [D.pair.dual.action,c.first,c.trivial,inv_one,one_mul,mul_one]

theorem dual₁ (g : I₀) (v : D.pair.S) : D.pair.Y.act₁ (c.j g) v = v := by
  obtain ⟨u,rfl⟩ := D.dualCover.surjective_units (Q := R.D.datum.flip) R.D.base v
  rw [← c.cover,c.dual₀]

theorem logarithm₀ (g : I₀) (v : D.pair.A) : D.pair.L.act₀ (c.j g) v = v := by
  refine c.logs.unique₀ (Q := R.D.datum.flip)
    (c.logs.divisible₀ (Q := R.D.datum.flip) R.D.base D.periods.l) R.D.base D.periods.l
    D.periods.ex D.dualCover (D.pair.L.act₀ (c.j g)).toMonoidHom (MonoidHom.id _) ?_ v
  intro x
  change D.pair.p.f₀ (D.pair.L.act₀ (c.j g) x) = D.pair.p.f₀ x
  rw [D.pair.p.eq₀,c.dual₀]

theorem logarithm₁ (g : I₀) (v : D.pair.B) : D.pair.L.act₁ (c.j g) v = v := by
  refine c.logs.unique₁ (c.logs.divisible₁ (Q := R.D.datum.flip) R.D.base D.periods.l)
    D.periods.ex (D.pair.L.act₁ (c.j g)).toMonoidHom (MonoidHom.id _) ?_ v
  intro x
  change D.pair.p.f₁ (D.pair.L.act₁ (c.j g) x) = D.pair.p.f₁ x
  rw [D.pair.p.eq₁,c.dual₁]

def unramified : (D.pair.translate c.shift.choose True.intro).Unramified where
  degree := c.degree
  φ := c.φ
  lift := c.lift
  geometric := c.shift.choose_spec
  dual i hi := by
    obtain ⟨g,rfl⟩ := (c.range i).mp hi
    exact c.parameter g
  first i hi := by
    obtain ⟨g,rfl⟩ := (c.range i).mp hi
    exact c.logarithm₀ g
  second i hi := by
    obtain ⟨g,rfl⟩ := (c.range i).mp hi
    exact c.logarithm₁ g

include c in
theorem scalar : D.pair.scalar = 1 :=
  (D.pair.translate_scalar c.shift.choose True.intro).symm.trans c.unramified.scalar

include c in
theorem normalized : E.relative = 1 := by rw [D.relative,c.scalar,inv_one,Units.val_one]

end InertiaData
end WallPinning
end Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
