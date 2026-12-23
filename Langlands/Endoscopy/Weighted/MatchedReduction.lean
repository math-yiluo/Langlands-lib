import Langlands.Endoscopy.Weighted.DiagramReduction
import Langlands.Endoscopy.Weighted.WeylSpecialization
import Langlands.Endoscopy.Weighted.UnramifiedPinning

/-! # Weyl comparison for matched pinnings -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit

namespace WeylCup.Model
variable {W : Type} [Group W]

/-- Bundle the base group so that models for different presentations of
matched pinnings can be identified by ordinary equality. -/
def bundle (M : Model W) : Σ G : GrpCat.{0}, Model G := ⟨GrpCat.of W, M⟩

theorem reference_eq {W' : Type} [Group W'] {M : Model W} {M' : Model W'}
    (h : M.bundle = M'.bundle) : M.reference = M'.reference :=
  congrArg (fun b : Σ G : GrpCat.{0}, Model G => b.2.reference) h
end WeylCup.Model

namespace MatchedPinning
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {R : MatchedRoots F} [Algebra R.K (SeparableClosure F)] [IsScalarTower F R.K (SeparableClosure F)]
  (E : MatchedPinning R) (M : WeylCup.Model.{0,0,0,0,0,0,0,0} E.W)

local notation "Γ" => Gal(SeparableClosure F/F)

/-- Root data and maps identifying the two reduced representatives with
specializations of common cycles modulo boundaries. -/
structure WeylReduction where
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
  r : R.q.RootMap E.C
  u : R.q.DualRoots p E.D
  d : R.q.WeilLift p (R.q.gauges b)
  signs : R.q.Signs R.m.ε
  lc : IsLocallyConstant E.t.v
  values : R.q.HasValues R.m.ε (r.root E.t.ν)
  T : WeylCup.Model.Specialization.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0} M p (R.q.coordinates b n r).enlarge.full
    (R.q.dualCoordinates b n u).enlarge.full
  middle : (R.q.coordinates b n r).enlarge.point.Pairing (R.q.dualCoordinates b n u).enlarge.cochain
  forget : TorusComplex.Natural (R.q.coordinates b n r).enlarge.forgetPoint
    (R.q.dualCoordinates b n u).enlarge.includeCochain middle E.Q
  extend : TorusComplex.Natural (R.q.coordinates b n r).enlarge.includeFull
    (R.q.dualCoordinates b n u).enlarge.dropPoint middle T.pairing
  induced : TorusComplex.Natural (R.q.coordinates b n r).projection
    ((R.q.dualCoordinates b n u).inclusion (R.q.regular_fromMiddle b n u dualRegular)) middle d.pairing
  cycles : T.Represents (R.q.reducedPoint b n r R.m.ε (E.t.relative E.i.j E.p.inverse))
    (R.q.reducedParameter b n u d.parameter)

namespace WeylReduction
variable {E M} (A : E.WeylReduction M)
include A

theorem relative : E.relative = ((M.reference)⁻¹ : ℂˣ) := by
  let := A.dualTop
  let := A.dualGroup
  let := A.weilGroup
  let J : R.q.ReductionPairing A.b A.n A.r A.u A.dualRegular A.d :=
    ⟨A.middle, A.T.pairing, A.forget, A.extend, A.induced⟩
  have hl := E.t.relative_lc E.i.j E.p.inverse E.p.inverse_lc A.lc
  have hy := E.t.relative_cycle E.i.j E.p.inverse E.p.inverse_lc (A.regular _ hl)
  have hv : R.q.HasValues R.m.ε (A.r.root (E.t.relative E.i.j E.p.inverse).2) := by
    change R.q.HasValues R.m.ε (A.r.root (E.t.ν * 1))
    rw [mul_one]
    exact A.values
  have hx := R.q.reducedPoint_cycle A.b A.n A.r R.m.ε E.Z.cycle A.signs hy hl hv
  have hz := R.q.reducedParameter_cycle A.b A.n A.u A.dualRegular A.d A.continuous E.Z.cycle A.odd
  exact (J.relativeConstant R.m.ε E.t E.Z E.p E.i.j A.continuous A.odd A.signs
    A.lc A.values R.asymmetric).trans (congrArg (fun a : ℂˣ => ((a⁻¹ : ℂˣ) : ℂ))
      (A.T.pair_eq A.cycles hx hz))

variable {R₀ : MatchedRoots F} [Algebra R₀.K (SeparableClosure F)]
  [IsScalarTower F R₀.K (SeparableClosure F)] {E₀ : MatchedPinning R₀} {M₀ : WeylCup.Model.{0,0,0,0,0,0,0,0} E₀.W}
  (A₀ : E₀.WeylReduction M₀) (h : M.bundle = M₀.bundle)
include A₀ h

theorem compare : E.relative = E₀.relative := by
  rw [A.relative, A₀.relative, WeylCup.Model.reference_eq h]

theorem normalized [Normal F R₀.K] (d : E₀.UnramifiedData) : E.relative = 1 :=
  (A.compare A₀ h).trans d.relative_one

end WeylReduction
end MatchedPinning
end Langlands.Endoscopy.Weighted
