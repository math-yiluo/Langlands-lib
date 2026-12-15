import Langlands.Endoscopy.Parameter.QuadraticWeilLift
import Langlands.VirtualRepresentation.Weil.GroupTransport
import Langlands.VirtualRepresentation.Weil.Dual
import Langlands.Weil.Representation.RestrictionDual
import Langlands.Weil.Representation.TwistClasses

/-! # Conjugate duality on irreducible Weil classes -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.QuadraticWeilLift
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Langlands.FiniteRepresentation
universe u v
variable {G : Type u} [Group G]

private theorem restrict_inner (f g : G →* G) (a : G) (h : ∀ x, f x = a⁻¹ * g x * a)
    (C : IsomorphismClasses.{0,u,v} ℂ G) : restrictClass f C = restrictClass g C := by
  induction C using Quotient.inductionOn with | h A
  refine Quotient.sound ⟨Representation.Equiv.mk
    (LinearMap.GeneralLinearGroup.toLinearEquiv (A.representation.asGroupHom a)) ?_⟩
  intro x
  change A.representation a * A.representation (f x) = A.representation (g x) * A.representation a
  rw [← map_mul, ← map_mul, h, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

private theorem dual_restrict (f : G →* G) (C : IsomorphismClasses.{0,u,v} ℂ G) :
    dualClass (restrictClass f C) = restrictClass f (dualClass C) := by
  induction C using Quotient.inductionOn with | h A
  exact Quotient.sound ⟨(restrictDualEquiv f A).symm⟩

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (s : QuadraticWeilLift F E)

/-- The continuous automorphism of the subgroup induced by the lift. -/
def continuousAction : weilSubgroup F E ≃ₜ* weilSubgroup F E where
  toMulEquiv := s.action
  continuous_toFun := s.continuous_action
  continuous_invFun := by
    have he : ⇑s.action.symm = fun x => s.square * s.action x * s.square⁻¹ := by
      funext x
      apply s.action.injective
      rw [MulEquiv.apply_symm_apply, map_mul, map_mul, map_inv, action_square, action_action]
      group
    change Continuous s.action.symm
    rw [he]
    exact (continuous_const.mul s.continuous_action).mul continuous_const

/-- Restrict along conjugation and take the contragredient. -/
def conjugateDual : IrreducibleBasis.{u,v} (weilSubgroup F E) ≃
    IrreducibleBasis.{u,v} (weilSubgroup F E) :=
  (restrictBasisEquiv s.continuousAction).trans dualBasisEquiv

theorem conjugateDual_class (b : IrreducibleBasis.{u,v} (weilSubgroup F E)) :
    underlyingClass _ (s.conjugateDual b) =
      dualClass (restrictClass s.action.toMonoidHom (underlyingClass _ b)) := by
  rw [conjugateDual, Equiv.trans_apply, underlyingClass_dualBasisEquiv,
    underlyingClass_restrictBasisEquiv]
  rfl

theorem conjugateDual_involutive : Function.Involutive s.conjugateDual.{u,v} := by
  intro b
  apply ExactCoefficients.basis_ext
  apply forgetPropertyClass_injective _
  change underlyingClass _ (s.conjugateDual (s.conjugateDual b)) = underlyingClass _ b
  rw [conjugateDual_class, conjugateDual_class, dual_restrict, dualClass_dualClass]
  generalize underlyingClass _ b = C
  induction C using Quotient.inductionOn with | h A
  exact restrict_inner (s.action.toMonoidHom.comp s.action.toMonoidHom) (MonoidHom.id _)
    s.square s.action_action (classOf A)

theorem conjugateDual_lift (t : QuadraticWeilLift F E) :
    s.conjugateDual.{u,v} = t.conjugateDual.{u,v} := by
  obtain ⟨a, rfl⟩ := s.exists_translate t
  apply Equiv.ext
  intro b
  apply ExactCoefficients.basis_ext
  apply forgetPropertyClass_injective _
  change underlyingClass _ (s.conjugateDual b) = underlyingClass _ ((s.translate a).conjugateDual b)
  rw [conjugateDual_class, conjugateDual_class]
  exact congrArg dualClass (restrict_inner _ _ a (s.translate_action a) _).symm

end Langlands.Endoscopy.Parameter.QuadraticWeilLift
