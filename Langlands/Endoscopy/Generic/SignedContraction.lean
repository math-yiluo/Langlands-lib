import Langlands.Group.GL.UpperUnipotent
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Principal contraction in general linear coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter GeneralLinear
open scoped _root_.Topology
universe f e y

/-- The matrix weights of the principal action yield the bounds in any
linearly equivalent coordinates and contract the unipotent subgroup. -/
def SignedContractionStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F]
    {E : Type e} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] (n : ℕ)
    (i : Y ≃L[F] Matrix (Fin n) (Fin n) E) (a : Fˣ →* GeneralLinear n E),
    (∀ (t : Fˣ) (X : Matrix (Fin n) (Fin n) E) j k,
      ((a t).val * X * ((a t)⁻¹).val) j k =
        ((t ^ (2 * j.val) / t ^ (2 * k.val) : Fˣ) : F) • X j k) →
    (∀ s : Fˣ, ‖(s : F)‖ < 1 → ∀ u : upperUnipotent n E,
      Tendsto (fun m : ℕ => (a (s ^ m))⁻¹ * u.val * a (s ^ m)) atTop (𝓝 1)) ∧
    ∃ (D : Fˣ → Y →L[F] Y) (C : ℝ), 0 < C ∧
      (∀ t y, i (D t y) = (a t).val * i y * ((a t)⁻¹).val) ∧
      ∀ t : Fˣ, ‖(t : F)‖ ≤ 1 → ∀ y,
        ((∀ j k, k ≤ j → i y j k = 0) → ‖D t⁻¹ y‖ ≤ ‖(t : F)‖ ^ 2 * (C * ‖y‖)) ∧
        ((∀ j k, j < k → i y j k = 0) → ‖D t y‖ ≤ C * ‖y‖)

end Langlands.Endoscopy.Generic
