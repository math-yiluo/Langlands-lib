import Langlands.Stabilization.Local.RealInversion
import Langlands.Global.IdeleAbsoluteValue

/-! # Retraction onto a complex factor of the idèle class group -/

noncomputable section
namespace Langlands.Stabilization.Local.ArchimedeanRetraction

open Langlands.Global Langlands.Global.AdelicFunctoriality RealInversion
open scoped NNReal

universe u

/-- A left inverse of the complex single-place map whose radius is the
square root of the normalized absolute value. -/
def Retracts {E : Type u} [Field E] [NumberField E] {w : InfinitePlace E}
    (hw : w.IsComplex) (r : IdeleClasses E →ₜ* ℂˣ) : Prop :=
  (∀ z, r (atComplex hw z) = z) ∧
  ∀ x, ‖(r x).val‖ ^ 2 = ((IdeleAbsoluteValue.ideleClass E x : ℝ≥0) : ℝ)

/-- At a complex place a continuous retraction exists. In a quadratic
extension above a real place it can be chosen equivariant. -/
def Statement : Prop :=
  (∀ {E : Type u} [Field E] [NumberField E] (w : InfinitePlace E) (hw : w.IsComplex),
    ∃ r : IdeleClasses E →ₜ* ℂˣ, Retracts hw r) ∧
  (∀ {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (w : InfinitePlace E) (hw : w.IsRamified F)
    (σ : E ≃ₐ[F] E) (_ : σ ≠ 1),
    ∃ r : IdeleClasses E →ₜ* ℂˣ, Retracts hw.isComplex r ∧
      ∀ x, r (ideleClassEquiv σ.toRingEquiv x) = conjugate (r x))

end Langlands.Stabilization.Local.ArchimedeanRetraction
