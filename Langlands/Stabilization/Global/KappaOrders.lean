import Langlands.Stabilization.Coefficient.Geometry
import Langlands.Endoscopy.Classical.EvenOrthogonal
import Langlands.Endoscopy.Parameter.UnitaryExtension

/-! # The component factor for the global twists -/

noncomputable section
namespace Langlands.Stabilization.Global

open Endoscopy Endoscopy.Data Endoscopy.Parameter Coefficient

universe u

variable {W : Type u} [Group W]

/-- The prescribed action on the dual in a matrix realization. It suffices to
have one lift of each `w` inducing that action in the given coordinates. -/
def HasLifts (L : TwistedMatrixLGroup W) {D : Type} [Group D] (e : D ≃* L.dual)
    (act : W → D → D) : Prop :=
  ∀ w : W, ∃ g : ComplexGL L.n, (g, w) ∈ L.group ∧
    ∀ x : D, g * (e x).val * g⁻¹ = (e (act w x)).val

/-- The matrix twist acts through the indicated map on the dual. -/
def HasTwist (L : TwistedMatrixLGroup W) {D : Type} [Group D] (e : D ≃* L.dual)
    (θ : D → D) : Prop :=
  ∀ x : D, L.twist * (e x).val * L.twist⁻¹ = (e (θ x)).val

/-- The component factor for twisted split general linear groups. -/
def SplitGLKappa : Prop :=
  ∀ {W : Type u} [Group W] (L : TwistedMatrixLGroup W) (N : ℕ), 0 < N →
    ∀ e : ComplexGL N ≃* L.dual, Continuous e → HasLifts L e (fun _ => id) →
    HasTwist L e (UnitaryExtension.theta N) →
    Nat.card (kappaG L) = 2 ∧ componentOrder (kappaG L) = 2

/-- The component factor for twisted restriction of scalars from a quadratic field. -/
def QuadraticGLKappa : Prop := by
  classical
  exact ∀ {W : Type u} [Group W] (L : TwistedMatrixLGroup W) (N : ℕ), 0 < N →
    ∀ H : Subgroup W, H.index = 2 →
    ∀ e : (ComplexGL N × ComplexGL N) ≃* L.dual, Continuous e →
    HasLifts L e (fun w x => if w ∈ H then x else x.swap) →
    HasTwist L e (fun x => (UnitaryExtension.theta N x.2, UnitaryExtension.theta N x.1)) →
    Nat.card (kappaG L) = 2 ∧ componentOrder (kappaG L) = 2

/-- The identity component is already trivial before imposing the outer twist. -/
def EvenOrthogonalKappa : Prop :=
  ∀ {W : Type u} [Group W] (L : TwistedMatrixLGroup W) (m : ℕ) (η : W →* ℤˣ),
    (m = 0 → η ≠ 1) → ∀ e : EvenOrthogonal.dual m ≃* L.dual,
    HasLifts L e (fun w => EvenOrthogonal.twist m η w) →
    kappaG L = ⊥ ∧ componentOrder (kappaG L) = 1

/-- The ordinary unitary case also has finite fixed centre. -/
def UnitaryKappa : Prop :=
  ∀ {W : Type u} [Group W] (L : TwistedMatrixLGroup W) (N : ℕ), 0 < N →
    ∀ (H : Subgroup W) (i : H.index = 2) (e : ComplexGL N ≃* L.dual),
    HasLifts L e (fun w => UnitaryExtension.action H i N w) →
    kappaG L = ⊥ ∧ componentOrder (kappaG L) = 1

/-- The orders of κ and its component group in the classical comparison. -/
def KappaOrdersStatement : Prop :=
  SplitGLKappa.{u} ∧ QuadraticGLKappa.{u} ∧ EvenOrthogonalKappa.{u} ∧ UnitaryKappa.{u}

end Langlands.Stabilization.Global
