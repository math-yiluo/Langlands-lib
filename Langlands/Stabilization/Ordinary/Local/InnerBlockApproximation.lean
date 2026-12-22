import Langlands.Global.GlobalCompletionWeakApproximation
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Group.Units

/-! # Weak approximation in the units of finite algebras -/

open Langlands.Global
open scoped TensorProduct

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v

namespace InnerBlock

variable {F : Type u} [Field F] [NumberField F] (S : Finset (FinitePlace F))
  (A : Type v) [Ring A] [Algebra F A]

/-- The scalar extensions at all archimedean places and the finite places in `S`. -/
abbrev LocalUnits :=
  (∀ w : InfinitePlace F, (InfiniteCompletion F w ⊗[F] A)ˣ) ×
    (∀ p : S, (FiniteCompletion F p.val ⊗[F] A)ˣ)

/-- Simultaneous scalar extension on units. -/
def diagonal (a : Aˣ) : LocalUnits S A :=
  (fun _ => Units.map Algebra.TensorProduct.includeRight.toMonoidHom a,
    fun _ => Units.map Algebra.TensorProduct.includeRight.toMonoidHom a)

end InnerBlock

/-- Weak approximation and vanishing on an open set for units of a finite-dimensional
associative algebra. A product of matrix algebras over a division algebra gives the
block description of a Levi subgroup of an inner form of a general linear group. -/
def InnerBlockApproximationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (S : Finset (FinitePlace F))
    (A : Type v) [Ring A] [Algebra F A] [Module.Finite F A],
    letI : ∀ w : InfinitePlace F, TopologicalSpace (InfiniteCompletion F w ⊗[F] A) :=
      fun w => moduleTopology (InfiniteCompletion F w) _
    letI : ∀ p : S, TopologicalSpace (FiniteCompletion F p.val ⊗[F] A) :=
      fun p => moduleTopology (FiniteCompletion F p.val) _
    DenseRange (InnerBlock.diagonal S A) ∧
    ∀ (O : Set (InnerBlock.LocalUnits S A)) (e : InnerBlock.LocalUnits S A → ℂ),
      IsOpen O → ContinuousOn e O →
      (∀ a : Aˣ, InnerBlock.diagonal S A a ∈ O → e (InnerBlock.diagonal S A a) = 0) →
      ∀ x ∈ O, e x = 0

end Langlands.Stabilization.Ordinary.Local
