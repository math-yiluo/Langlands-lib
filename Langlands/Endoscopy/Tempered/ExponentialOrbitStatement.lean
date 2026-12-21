import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! # A neighborhood in an exponential conjugacy orbit -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open NormedSpace

/-- Surjectivity onto the designated parameter space and containment of
small exponential conjugates in a set imply that it is a neighborhood. -/
def ExponentialOrbitStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F] [CompleteSpace F]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    {P V : Type} [NormedAddCommGroup P] [NormedSpace F P]
    [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
    (i : P →L[F] A) (j : V →L[F] A) (x : V) (s : Set V),
    Topology.IsEmbedding j →
    (∀ v, ∃ y, j x * i y - i y * j x = j v) →
    (∀ᶠ y in 𝓝 0, ∃ v ∈ s, j v = exp (-(i y)) * j x * exp (i y)) →
    s ∈ 𝓝 x

end Langlands.Endoscopy.Tempered
