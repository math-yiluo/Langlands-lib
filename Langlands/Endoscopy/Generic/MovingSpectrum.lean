import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra

/-! # The spectral bound on the moving directions -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Polynomial
universe f k m a

/-- A spectral neighborhood of one passes to every invariant block of the
conjugation action. The polynomial may be any annihilator of the acting element. -/
def MovingSpectrumStatement : Prop :=
  ∀ {F : Type f} [Field F] (K : Type k) [NormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] [Algebra F K]
    {M : Type m} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    {A : Type a} [Ring A] [Algebra F A] (i : M →ₗ[F] A) (D : M →ₗ[F] M)
    (u : A) (q : F[X]), Function.Injective i → (∀ x, u * i (D x) = i x * u) →
    aeval u q = 0 → (∀ y : K, aeval y q = 0 → ‖y - 1‖ < ‖(2 : K)‖) →
    ∀ z : K, aeval z D.charpoly = 0 → ‖z - 1‖ < ‖(2 : K)‖

end Langlands.Endoscopy.Generic
