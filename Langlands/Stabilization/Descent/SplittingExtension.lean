import Langlands.Stabilization.Descent.SplittingTransfer
import Langlands.Endoscopy.SimultaneousTransfer
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Descent to a smaller set of places in the splitting formulas -/

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy.SimultaneousTransfer
open scoped TensorProduct Classical

universe u v w t

/-- After comparison at the proper Levis, the discrepancy is determined by
one tensor and the residual term in MW VII.2.4. The last two implications
are used with zero residual and with the quasi-split convention respectively. -/
def SplittingDiscrepancy : Prop :=
  ∀ {L : Type w} [Fintype L] (top : L) (weight : L → ℂ)
    (U B : L → ModuleCat.{u} ℂ) (A : ModuleCat.{u} ℂ)
    (r : ∀ i, U i →ₗ[ℂ] ℂ) (I : ∀ i, B i →ₗ[ℂ] A)
    (D E : ∀ i, U i ⊗[ℂ] B i) (a e C : A),
    weight top = 1 → (∀ i, i ≠ top → E i = D i) →
    a = ∑ i, weight i • splittingContract (r i) (I i) (D i) →
    e = C + ∑ i, weight i • splittingContract (r i) (I i) (E i) →
    e - a = C + splittingContract (r top) (I top) (E top - D top) ∧
    (C = 0 → E top = D top → e = a) ∧
    (e = a → E top = D top → C = 0)

/-- For each admissible choice of hyperspecial spaces, contract stable
Levi tensors with the weighted forms. The resulting distributions descend
to one common stable quotient functional on an adjoint conjugacy class. -/
def SplittingStableExtension : Prop :=
  ∀ {P L : Type w} [Fintype L] (V S : Finset P) (K G : P → Type t)
    [∀ v, Group (G v)] [∀ v, MulAction (G v) (K v)]
    (KM M : L → P → Type t) [∀ i v, Group (M i v)] [∀ i v, MulAction (M i v) (KM i v)]
    (cut : ∀ i v, K v → KM i v) (allowed : Set (∀ v, K v)) (k : ∀ v, K v)
    (weight : L → ℂ) (A : Tests.{u,v}) (B : L → Tests.{u,v}) (U : L → ModuleCat.{u} ℂ)
    (c : ∀ i, A.Test →ₗ[ℂ] (B i).Q)
    (s : ∀ i, (∀ v, K v) → (U i →ₗ[ℂ] ℂ))
    (D : ∀ i, (∀ v, KM i v) → (U i ⊗[ℂ] Module.Dual ℂ (B i).Q))
    (a : (∀ v, K v) → Module.Dual ℂ A.Test),
    V ⊆ S → k ∈ allowed →
    (∀ i, A.kernel ≤ LinearMap.ker (c i)) →
    (∀ k' ∈ allowed, ∀ i, ∀ v ∉ S, (∃ g : G v, g • k v = k' v) →
      ∃ m : M i v, m • cut i v (k v) = cut i v (k' v)) →
    (∀ k' ∈ allowed, ∀ i, (∀ v ∉ S, ∃ m : M i v, m • cut i v (k v) = cut i v (k' v)) →
      D i (fun v => cut i v (k v)) = D i (fun v => cut i v (k' v))) →
    (∀ k' ∈ allowed, ∀ i, (∀ v ∈ S, v ∉ V → ∃ g : G v, g • k v = k' v) → s i k = s i k') →
    (∀ k' ∈ allowed, a k' = ∑ i, weight i •
      splittingContract (s i k') (c i).dualMap (D i (fun v => cut i v (k' v)))) →
    ∃ δ : Module.Dual ℂ A.Q, ∀ k' ∈ allowed,
      (∀ v ∉ V, ∃ g : G v, g • k v = k' v) → a k' = δ.comp A.classOf

/-- Tensor consequences of MW VII.2.4 (10) and VII.2.5. -/
def SplittingExtensionStatement : Prop :=
  SplittingDiscrepancy.{u,w} ∧ SplittingStableExtension.{u,v,w,t}

end Langlands.Stabilization.Descent
