import Langlands.Shimura.PEL.RegularFormClasses
import Langlands.Shimura.Unitary.CMData
import Mathlib.LinearAlgebra.Determinant

/-! # The arithmetic of locally standard Harris forms -/

noncomputable section

open NumberField _root_.Algebra
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL

open Global

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Af" => FiniteAdeles ℚ
local notation "CF" => (Af ⊗[ℚ] F)

/-- Quadratic conjugation on the actual finite-adelic center. -/
def harrisFiniteCenterConjugation : CF →ₐ[ℚ] CF :=
  Algebra.TensorProduct.map (AlgHom.id ℚ Af)
    (((cmConjugation E F).restrictScalars ℚ).toAlgHom)

/-- Totally positive scalars of the fixed field whose finite-adelic
class is a rational idele times a quadratic norm. -/
def HarrisLocallyStandardCenter : Type _ :=
  {a : Eˣ // (∀ τ : E →+* ℝ, 0 < τ (a : E)) ∧
    ∃ (c : Afˣ) (z : CFˣ),
      (1 : Af) ⊗ₜ[ℚ] (algebraMap E F (a : E)) =
        algebraMap Af CF (c : Af) * (z : CF) *
          harrisFiniteCenterConjugation (E := E) (F := F) (z : CF)}

/-- The positive rational classes of regular forms for the original
right adjoint involution of the Harris trace pairing. -/
abbrev HarrisRegularFormClasses := LocallyStandardRegularForm.Classes D.rationalInvolution

/-- The arithmetic classification used for full finite-adelic Harris levels.
The map from the fixed field to the algebra factors through the CM center.
In odd degree the central representatives give precisely the rational
scalar and quadratic-norm relation on their classes. -/
def HarrisFormArithmeticStatement [IsScalarTower E F A] : Prop :=
  Finite (HarrisRegularFormClasses D) ∧
  (Even n → Subsingleton (HarrisRegularFormClasses D)) ∧
  (Odd n →
    ∃ make : HarrisLocallyStandardCenter (E := E) (F := F) →
        LocallyStandardRegularForm D.rationalInvolution,
      (∀ a, ((make a).unit : A) = algebraMap E A (a.val : E)) ∧
      Function.Surjective (LocallyStandardRegularForm.classOf D.rationalInvolution ∘ make) ∧
      ∀ a b, LocallyStandardRegularForm.classOf D.rationalInvolution (make a) =
          LocallyStandardRegularForm.classOf D.rationalInvolution (make b) ↔
        ∃ (c : ℚˣ) (z : Fˣ), 0 < (c : ℚ) ∧
          (a.val : E) = (b.val : E) * algebraMap ℚ E (c : ℚ) * Algebra.norm E (z : F))

end Langlands.Shimura.PEL
