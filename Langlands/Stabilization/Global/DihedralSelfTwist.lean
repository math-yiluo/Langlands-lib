import Langlands.Stabilization.Global.DihedralReflection

/-! # A determinant self-twist at the real place of the dihedral comparison -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical MatrixGroups
open Langlands.Global Langlands.Endoscopy.EllipticSL2

namespace Langlands.Stabilization.Global
universe k z

namespace Dihedral.PacketTest
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f)

/-- The local representations are the distinct sign spaces of one general
linear representation. The grading anticommutes with negative determinant. -/
def RealSelfTwist (v : R.places) (α : PlaceGroupPoints F X.G v.val ≃ₜ* SL(2, ℝ)) : Prop :=
  Function.Injective (R.sign v) ∧
  ∃ ρ : GL (Fin 2) ℝ →* ((∀ b, (R.rep v b).V) →L[ℂ] (∀ b, (R.rep v b).V)),
    (∀ x h b, ρ (Matrix.SpecialLinearGroup.toGL (α x)) h b = (R.rep v b).π x (h b)) ∧
    ∀ g : GL (Fin 2) ℝ, g.val.det < 0 → ∀ h b,
      ρ g (fun i => R.sign v i • h i) b = (-R.sign v b) • ρ g h b

/-- Relabel a tuple at one place. -/
def relabel (v : R.places) (τ : Equiv.Perm (R.label v)) (a : R.Labels) : R.Labels :=
  Function.update a v (τ (a v))

end Dihedral.PacketTest

/-- Conjugation by `diag(-1,1)` exchanges the local actions, complements the
type (a) multiplicities and transports each product trace to its partner. -/
def DihedralSelfTwistStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    {S : Finset (FinitePlace F)} {f : X.Level S} (R : Dihedral.PacketTest.{k,z} X S f)
    (v : R.places) (α : PlaceGroupPoints F X.G v.val ≃ₜ* SL(2, ℝ)), R.RealSelfTwist v α →
    ∃ τ : Equiv.Perm (R.label v), Function.Involutive τ ∧
      (∀ b, R.sign v (τ b) = -R.sign v b) ∧ Function.Involutive (R.relabel v τ) ∧
      (∀ a, R.globalSign (R.relabel v τ a) = -R.globalSign a ∧
        R.multiplicity (R.relabel v τ a) + R.multiplicity a = 1) ∧
      ∀ q : X.D.localTests R.σ v.val,
        (∀ x, q.val x = (R.test v).val (α.symm (dilate (-1) (α x)))) →
        R.ExchangesSigns v q ∧ ∀ a,
          R.productTrace a (Function.update R.test v q) = R.productTrace (R.relabel v τ a) R.test

end Langlands.Stabilization.Global
