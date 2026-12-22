import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Regularity from a frame of infinitesimal centralizers -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter

universe f y b v

/-- A frame at one point gives nearby centralizers and identifies the
kernel of the invariant differential with the commutator space. -/
def CentralizerFrameStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [CompleteSpace F]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    {B : Type b} [NormedAddCommGroup B] [NormedSpace F B] [FiniteDimensional F B]
    {R : Type v} [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R]
    (i : Y →L[F] R) (t : R →ₗ[F] F) (x : Y) (C : Y → B →L[F] Y) (q : Y →L[F] B),
    Function.Injective i → (∀ a b, t (a * b) = t (b * a)) →
    (∀ y, (∀ z, t (i y * i z) = 0) → y = 0) →
    (∀ z, i x * i z - i z * i x ∈ i.range) →
    Function.Injective (C x) → ContinuousAt C x →
    (∀ z, Commute (i z) (i x) → z ∈ (C x).range) →
    (∀ᶠ w in 𝓝 x, ∀ b, Commute (i (C w b)) (i w)) →
    (∀ z, q z = 0 ↔ ∀ b, t (i (C x b) * i z) = 0) →
    (∃ d : Y →L[F] Y, (∀ z, i (d z) = i x * i z - i z * i x) ∧
      q.range = ⊤ ∧ q.ker = d.range) ∧
    ∀ᶠ w in 𝓝 x, ∀ z, Commute (i z) (i w) ↔ z ∈ (C w).range

end Langlands.Endoscopy.Tempered
