import Langlands.Stabilization.Geometric.Descent.EndoscopicSum

/-! # Comparing the two rational descent formulas by induction -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}

/-- Apply the hypothesis to a coefficient problem equipped with a presentation of
its central datum as a kernel. All coefficients and tests stay fixed. -/
theorem InductionHypothesis.of_kernel {B : CoefficientCase.{u,v,w,r} F}
    (ih : InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' X.cases))
    (hm : B ∈ X.cases) (hs : InductionStep B.G G)
    (hk : ∃ (R : GlobalKGroup F) (p : GlobalCentralExtension B.G R), B.Z = p.globalKernel) :
    B.C.EllipticComparison := by
  rcases B with ⟨H, Z, ζ, S, T, D, C⟩
  change ∃ (R : GlobalKGroup F) (p : GlobalCentralExtension H R), Z = p.globalKernel at hk
  obtain ⟨R, p, hp⟩ := hk
  subst Z
  exact ih ⟨H, R, p, ζ, S, T, D, C⟩ hm hs

namespace MeasuredSystem

variable {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{u,v,w,r} A}
    {hc : RationalComponentRatioStatement.{u}} {hb : UnipotentBoundedStatement.{u}}
    (Y : MeasuredSystem X C e hc hb)

/-- The induction requirement only concerns groups occurring with nonzero weight. -/
def Smaller : Prop := ∀ d h, InductionStep (Y.slice d h).H G

variable (ih : InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' X.cases))
    (hs : Y.Smaller)

include ih hs in
theorem comparison (d : RationalFibre q (A.semisimple e)) (h : Y.sum.weight d ≠ 0) :
    (Y.sum.term d h).C.EllipticComparison := by
  obtain ⟨R, p, hp, _⟩ := (Y.measured d h).some.projection
  exact ih.of_kernel (B := (Y.slice d h).data.term.problem) (Y.slice d h).mem (hs d h) ⟨R, p, hp⟩

include ih hs in
theorem endoscopicInner_eq_inner (hr : CoefficientRecursionStatement.{u,v,w,r}) :
    Y.sum.endoscopicInner = Y.sum.inner := by
  apply Y.sum.endoscopicInner_eq_inner
  intro d h
  exact (Y.sum.term d h).C.eqOn_unipotent hr (Y.slice d h).elliptic
    (fun a ha _ hadm => (Y.comparison ih hs d h).1 a ha hadm)

include ih hs in
/-- Under smaller-group induction, (2.8) at an admissible label is equivalent to
coefficient comparison there. The weighted endoscopic sum has finite support. -/
theorem endoscopic_descent_iff (hr : CoefficientRecursionStatement.{u,v,w,r})
    (ho : UnipotentOutsideStatement.{u}) (hR : RationalUnipotentRatioStatement.{u})
    (hu : UnipotentCentralProjectionStatement.{u,v,w,r,u}) (hcl : UnipotentClassStatement.{u})
    (hd : InvariantDescentStatement.{u,v,w,r}) (hadm : A.admissibleΓ e) :
    (Function.support fun d => Y.sum.weight d * Y.sum.endoscopicInner d).Finite ∧
      (C.aEndEll e = Y.sum.endoscopicValue ↔ C.aEndEll e = C.aEll e) := by
  obtain ⟨hf, he⟩ := Y.descent ho hR hu hcl hd hadm
  unfold InvariantSum.endoscopicValue
  rw [Y.endoscopicInner_eq_inner ih hs hr, he]
  exact ⟨hf, Iff.rfl⟩

end MeasuredSystem

end Langlands.Stabilization.Geometric.Descent
