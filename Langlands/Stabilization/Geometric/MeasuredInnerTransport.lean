import Langlands.Stabilization.Geometric.FiniteTensorPullback

/-! # Conjugate added tests on a common extension -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.Induction
open Langlands.QuotientIntegration MeasureTheory
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

namespace Langlands.Stabilization.Geometric

open CoefficientCase PlaceProjection
attribute [local instance] Component.pointTopology MeasuredClass.quotientMeasurable

variable {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {I : Type}

namespace MeasuredClass

variable {k : ↥(Z.BoundedClasses W)} {L : finiteHecke ζ W →ₗ[ℂ] ℂ} (m : MeasuredClass k L)

/-- Right translation on the quotient by the centralizer of the chosen representative. -/
def right (t : G.ComponentPoints W m.j) : m.Quot ≃ᵐ m.Quot where
  toFun := quotientRight _ t
  invFun := quotientRight _ t⁻¹
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h a =>
      change Quotient.mk _ (a * t * t⁻¹) = Quotient.mk _ a
      rw [mul_inv_cancel_right]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h a =>
      change Quotient.mk _ (a * t⁻¹ * t) = Quotient.mk _ a
      rw [inv_mul_cancel_right]
  measurable_toFun := (m.m.invariant t).measurable
  measurable_invFun := (m.m.invariant t⁻¹).measurable

theorem matches_of_conjugate {f g : I → G.Points W → ℂ} (t : G.ComponentPoints W m.j)
    (h : ∀ i x, f i ⟨m.j,x⟩ = g i ⟨m.j,t⁻¹ * x * t⟩) : m.Matches m f g := by
  refine ⟨m.right t,m.m.invariant t,fun i => ?_⟩
  filter_upwards with q
  apply congrArg ((m.scale : ℂ) * ·)
  induction q using Quotient.inductionOn with
  | h a =>
    change f i ⟨m.j,a⁻¹ * m.x * a⟩ = g i ⟨m.j,(a * t)⁻¹ * m.x * (a * t)⟩
    rw [h,mul_inv_rev]
    simp only [mul_assoc]

end MeasuredClass

variable [DecidableEq (Place F)] {A B : CoefficientCase.{0,0,0,0} F}
    {Y : A.Enlargement W} {U : B.Enlargement W}

theorem CoefficientCase.Enlargement.Measures.matches_of_conjugate (m : Y.Measures)
    (f g : I → Y.P.tests)
    (h : ∀ j, ∃ t : A.G.ComponentPoints (W \ A.V) j, ∀ i x,
      (f i).val ⟨j,x⟩ = (g i).val ⟨j,t⁻¹ * x * t⟩) : m.Matches m (Equiv.refl _) f g := by
  intro k
  obtain ⟨t,ht⟩ := h (m.measured k).j
  exact (m.measured k).matches_of_conjugate t ht

namespace StableLeviLabel.Presentation.TensorChange

variable {a b : StableLeviLabel.Presentation V W}

/-- Pullback along the indicated central extension at the added places. -/
structure Projection (P : a.TensorChange b) where
  q : GlobalCentralExtension b.G a.G
  reflects : q.ReflectsTorus b.Z a.Z (W \ V)
  pull : ∀ f, (P.extra f).val = pullExtra a b q f

theorem Projection.finite {P : a.TensorChange b} (p : P.Projection) : P.PreservesFinite :=
  P.preservesFinite_of_pull p.q p.reflects p.pull

end StableLeviLabel.Presentation.TensorChange

namespace CoefficientSystem.Resolved.StableBlock.Common

variable {D : CoefficientSystem.{0,0,0,0} F} {X : D.Resolved}
    {M K : X.StableBlock W} {E : M.Presentations V} {N : K.Presentations V}
    (C : Common E N) (i : M.Index)
    {c : Option Y.D.ΔE} {d : Option U.D.ΔE} {J : Type}
    (T : (E.data i).PairFamily Y c J) (P : (N.data (C.change.matching.index i)).PairFamily U d I)
    (r : I → J)

/-- It suffices that the lifted tests be conjugate pointwise, using one
conjugation on each component of the common group. -/
theorem targetTransport_of_conjugate
    (p : (C.left.tensor i).Projection) (s : (C.rightTensor i).Projection)
    (m : (C.target.data (C.left.change.matching.index i)).Y.Measures)
    (h : let a := C.target.data (C.left.change.matching.index i)
         ∀ j, ∃ t : a.G.ComponentPoints (W \ V) j, ∀ u x,
           (T.target (r u)).val (p.q.projectPoint ⟨j,x⟩) =
             (P.target u).val (s.q.projectPoint ⟨j,t⁻¹ * x * t⟩)) :
    C.TargetTransport i T P r := by
  refine ⟨p.finite,s.finite,m,m.matches_of_conjugate _ _ ?_⟩
  intro j
  obtain ⟨t,ht⟩ := h j
  refine ⟨t,fun u x => ?_⟩
  rw [p.pull,s.pull]
  exact ht u x

end CoefficientSystem.Resolved.StableBlock.Common
end Langlands.Stabilization.Geometric
