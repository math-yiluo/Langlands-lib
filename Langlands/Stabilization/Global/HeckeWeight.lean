import Langlands.Stabilization.Global.HeckeKernels
import Langlands.Stabilization.Global.KappaOrders
import Langlands.Stabilization.Global.EvenCentre
import Langlands.Stabilization.Coefficient.Comparison

/-! # Elliptic weights for the three global twists -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Global
open Endoscopy Endoscopy.Data Endoscopy.Parameter Coefficient

universe u

namespace HeckeCentre

variable {W : Type u} [Group W]

open scoped Classical in
/-- Matrix coordinates for the ambient group. The second index is
the predicted component order in Arthur's formula. -/
inductive Model (L : TwistedMatrixLGroup W) : ℕ → Prop where
  | split (N : ℕ) (positive : 0 < N) (e : ComplexGL N ≃* L.dual)
      (cont : Continuous e) (lifts : HasLifts L e (fun _ => id))
      (twist : HasTwist L e (UnitaryExtension.theta N)) : Model L 2
  | quadratic (N : ℕ) (positive : 0 < N) (H : Subgroup W) (two : H.index = 2)
      (e : (ComplexGL N × ComplexGL N) ≃* L.dual) (cont : Continuous e)
      (lifts : HasLifts L e (fun w x => if w ∈ H then x else x.swap))
      (twist : HasTwist L e (fun x =>
        (UnitaryExtension.theta N x.2, UnitaryExtension.theta N x.1))) : Model L 2
  | even (m : ℕ) (η : W →* ℤˣ) (disc : m = 0 → η ≠ 1)
      (e : EvenOrthogonal.dual m ≃* L.dual)
      (lifts : HasLifts L e (fun w => EvenOrthogonal.twist m η w))
      (twist : HasTwist L e (EvenOrthogonal.dualAction m (-1)))
      (binary : m = 0 → ∀ x y : EvenOrthogonal.dual m, x * y = y * x) : Model L 1

variable [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}

/-- Arthur (3.2.6) for an ambient component order `c`. -/
def weight (D : EndoscopicDatum L a) (c : ℕ) : ℚ :=
  (c : ℚ)⁻¹ * (barredCentreOrder D : ℚ)⁻¹ * (Nat.card D.Out : ℚ)⁻¹

/-- For a general datum the two obstructions are retained. -/
def corrected (A : GlobalData F D) : ℚ :=
  arthurCoefficient A / ((kappaRestriction A.θ).range.index * (centralDefect D : ℚ))

end HeckeCentre

open HeckeCentre

/-- The precise correction in general, and the specialization of
(3.2.4)–(3.2.6) for the global twists. -/
def HeckeWeightStatement : Prop :=
  MWArthurCoefficientStatement.{u} → ArthurDeterminantStatement.{u} →
  OutKernelStatement.{u} → AutomorphismIndicesStatement.{u} →
  EvenFixedCentreStatement.{u} → KappaOrdersStatement.{u} →
  KerOneStatement → HeckeKernelsStatement.{u} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (A : GlobalData F D), L.toMatrixLGroup.IsReductiveModel → HasDiagonalCartan D.dual →
    corrected A = mwCoefficient A ∧
    ∀ c, Model L c →
      componentOrder (kappaG L) = c ∧ j A = (c : ℚ) ∧
      Function.Surjective (kappaRestriction A.θ) ∧ centralDefect D = 1 ∧
      mwCoefficient A = arthurCoefficient A ∧
      mwCoefficient A = (c : ℚ)⁻¹ * ksCoefficient A ∧
      (CyclicPieces A.G.ρ → CyclicPieces A.H.ρ →
        k A = 1 ∧ mwCoefficient A = weight D c)

end Langlands.Stabilization.Global
