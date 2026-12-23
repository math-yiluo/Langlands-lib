import Langlands.Endoscopy.Weighted.MatchedReduction
import Langlands.Endoscopy.Weighted.DiagramFullParameter

/-! # Matched pinnings and the comparison on all root coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit

namespace MatchedPinning
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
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

variable {R₀ : MatchedRoots F} [Algebra R₀.K (SeparableClosure F)]
  [IsScalarTower F R₀.K (SeparableClosure F)] {E₀ : MatchedPinning R₀} {M₀ : WeylCup.Model.{0,0,0,0,0,0,0,0} E₀.W}
  (A₀ : E₀.FullReduction M₀) (h : A.Represents) (h₀ : A₀.Represents) (he : M.bundle = M₀.bundle)
include A A₀ h h₀ he

theorem compare : E.relative = E₀.relative := by
  rw [A.relative h, A₀.relative h₀, WeylCup.Model.reference_eq he]

theorem normalized [Normal F R₀.K] (d : E₀.UnramifiedData) : E.relative = 1 :=
  (A.compare A₀ h h₀ he).trans d.relative_one

variable {G₁ G₂ X₁ X₂ : Type*} [Group G₁] [Group G₂]
  {B₁ : TwistedSpace G₁ X₁} {B₂ : TwistedSpace G₂ X₂}
  (lam₁ : ExtensionData B₁) (lamZ : ExtensionData B₂) (δ : X₁) (γ₀ : X₂)

theorem multiplier_one [Normal F R₀.K] (d : E₀.UnramifiedData)
    (hχ : E.i.j.character E.Q E.Z.cycle = E.orbit.χ) (hδ : δ ∈ lam₁.coset) (hγ₀ : γ₀ ∈ lamZ.coset) :
    E.multiplier lam₁ lamZ δ γ₀ = 1 := by
  apply Units.ext
  exact (E.multiplier_of_mem lam₁ lamZ δ γ₀ hχ hδ hγ₀).trans (A.normalized A₀ h h₀ he d)

end FullReduction
end MatchedPinning
end Langlands.Endoscopy.Weighted
