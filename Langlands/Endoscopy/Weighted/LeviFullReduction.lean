import Langlands.Endoscopy.Weighted.MatchedFullReduction
import Langlands.Endoscopy.Weighted.LeviUnramifiedPinning

/-! # Comparison with an unramified reference on the covering Levi -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.CoveringLevi
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit

namespace MatchedPinning
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
section
variable
  {R : MatchedRoots F} [Algebra R.K (SeparableClosure F)] [IsScalarTower F R.K (SeparableClosure F)]
  (E : MatchedPinning R) (M : WeylCup.Model.{0,0,0,0,0,0,0,0} E.W)

local notation "Γ" => Gal(SeparableClosure F/F)

/-- The two enlargements for a matched pinning, with the adjoint maps
to a common Weyl model. -/
structure FullReduction where
  [dualTop : TopologicalSpace E.U']
  [dualGroup : IsTopologicalGroup E.U']
  [weilGroup : IsTopologicalGroup E.W]
  p : E.W →* Γ
  dense : DenseRange p
  continuous : Continuous p
  regular : ∀ f : Γ → E.U, IsLocallyConstant f → E.C.regular f
  dualRegular : ∀ f, E.D.regular f ↔ Continuous f
  b : R.R.CorootSystem dense regular E.Q R.q.s E.Z.representative
  n : R.R.Index → ℤ
  odd : ∀ i ∈ R.q.support, Odd (n i)
  r : DiagramTransferRoots.NormRoots E.C R.R
  u : R.q.DualNormRoots p E.D E.Z.representative
  d : R.q.WeilLift p (R.q.gauges b)
  signs : R.q.AllSigns R.m.ε
  lc : IsLocallyConstant E.t.v
  values : r.HasValues R.m.ε E.t.ν
  inner : R.q.ReductionPairing b n (R.q.onSupport r) (R.q.supportedDual u) dualRegular d
  T : WeylCup.Model.Specialization.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0} M p
    (R.q.fullGeom b n r).full (R.q.fullDual b n u).full
  middle : (R.q.fullGeom b n r).point.Pairing (R.q.fullDual b n u).cochain
  forget : TorusComplex.Natural (R.q.fullGeom b n r).forgetPoint
    (R.q.fullDual b n u).includeCochain middle inner.full
  extend : TorusComplex.Natural (R.q.fullGeom b n r).includeFull
    (R.q.fullDual b n u).dropPoint middle T.pairing

namespace FullReduction
variable {E M} (A : E.FullReduction M)

/-- Compare the explicit cochains with the two reference cycles up to boundaries. -/
abbrev Represents :=
  let := A.dualTop
  let := A.dualGroup
  let := A.weilGroup
  A.T.Represents (R.q.fullPoint A.b A.n A.r R.m.ε (E.t.relative E.i.j E.p.inverse))
    (R.q.fullParameter A.b A.n A.u A.d.parameter)

theorem relative (h : A.Represents) : E.relative = ((M.reference)⁻¹ : ℂˣ) := by
  let := A.dualTop
  let := A.dualGroup
  let := A.weilGroup
  have hl := E.t.relative_lc E.i.j E.p.inverse E.p.inverse_lc A.lc
  have hy := E.t.relative_cycle E.i.j E.p.inverse E.p.inverse_lc (A.regular _ hl)
  have hv : A.r.HasValues R.m.ε (E.t.relative E.i.j E.p.inverse).2 := by
    change A.r.HasValues R.m.ε (E.t.ν * 1)
    rw [mul_one]
    exact A.values
  have hx := R.q.inner_cycle A.b A.n A.r R.m.ε E.Z.cycle A.signs hy hl hv
  have hz := R.q.reducedParameter_cycle A.b A.n (R.q.supportedDual A.u) A.dualRegular A.d
    A.continuous E.Z.cycle A.odd
  have he := (R.q.geomLift A.b A.n A.r R.m.ε E.Z.cycle A.signs hy hl hv).pair
    (R.q.dualLift A.b A.n A.u A.dualRegular A.d A.continuous E.Z.cycle A.odd)
    A.inner.full A.middle A.T.pairing A.forget A.extend hx hz
  rw [R.q.geomLift_eq, R.q.dualLift_eq] at he
  have hm := A.T.pair_eq h (R.q.fullPoint_cycle A.b A.n A.r R.m.ε E.Z.cycle A.signs hy hl hv)
    (R.q.fullParameter_cycle A.b A.n A.u A.dualRegular A.d A.continuous E.Z.cycle A.odd)
  exact (A.inner.relativeConstant R.m.ε E.t E.Z E.p E.i.j A.continuous A.odd A.signs.restrict
    A.lc (R.q.onSupport_values A.r R.m.ε E.t.ν A.values) R.asymmetric).trans
      (congrArg (fun a : ℂˣ => ((a⁻¹ : ℂˣ) : ℂ)) (he.trans hm))

end FullReduction
end

/-- All geometric and dual coordinates and their explicit boundaries
    for the specialization of one Weyl model to a matched pinning. -/
structure Realization {R : MatchedRoots F} (E : MatchedPinning R) where
  [alg : Algebra R.K (SeparableClosure F)]
  [tower : IsScalarTower F R.K (SeparableClosure F)]
  model : WeylCup.Model.{0,0,0,0,0,0,0,0} E.W
  reduction : E.FullReduction model
  cycles : reduction.Represents

variable {R : MatchedRoots F} {E : MatchedPinning R}

namespace Realization
variable (A : E.Realization)

theorem relative : E.relative = ((A.model.reference)⁻¹ : ℂˣ) := by
  let := A.alg
  let := A.tower
  exact A.reduction.relative A.cycles

variable {R₀ : MatchedRoots F} {E₀ : MatchedPinning R₀} (A₀ : E₀.Realization)

theorem compare (he : A.model.bundle = A₀.model.bundle) : E.relative = E₀.relative := by
  rw [A.relative, A₀.relative, WeylCup.Model.reference_eq he]

end Realization

/-- A reference calculation on an unramified torus. The other matching
    tori can have arbitrary ramification. -/
structure Reference (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] where
  roots : MatchedRoots F
  pinning : MatchedPinning roots
  realization : pinning.Realization
  [normal : Normal F roots.K]
  data : @UnramifiedData F _ _ _ _ _ roots realization.alg realization.tower pinning

namespace Reference
variable (D : Reference F)

include D in
theorem normalized (A : E.Realization) (h : A.model.bundle = D.realization.model.bundle) :
    E.relative = 1 := by
  let := D.normal
  let := D.realization.alg
  let := D.realization.tower
  exact (A.compare D.realization h).trans D.data.relative_one

/-- Comparison at the level of the actual two extension values, allowing
    both origins to be translated together. -/
theorem multiplier {G₁ G₂ X₁ X₂ : Type*} [Group G₁] [Group G₂]
    {B₁ : TwistedSpace G₁ X₁} {B₂ : TwistedSpace G₂ X₂}
    (A : E.Realization) (h : A.model.bundle = D.realization.model.bundle)
    (lam₁ : ExtensionData B₁) (lamZ : ExtensionData B₂) (δ : X₁) (γ₀ : X₂)
    (hχ : E.i.j.character E.Q E.Z.cycle = E.orbit.χ) :
    E.multiplier lam₁ lamZ δ γ₀ = (lam₁.value δ)⁻¹ * lamZ.value γ₀ := by
  apply Units.ext
  rw [E.multiplier_eq _ _ _ _ hχ, D.normalized A h, one_mul]

end Reference
end MatchedPinning
end Langlands.Endoscopy.Weighted.CoveringLevi
