import Langlands.Ngo.Counting.LoopNorm
import Langlands.Endoscopy.StableOrbit
import Mathlib.Data.ZMod.Basic

/-! # Frobenius evaluation on cocycles trivial on inertia -/

namespace Langlands.Ngo.Counting

open Endoscopy.TwistedConjugacy

universe u v

/-- The nonnegative powers of `F` are dense modulo `I`, and the exponent
modulo any positive integer extends continuously to the group modulo `I`. -/
def IsFrobeniusLift {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (I : Subgroup Γ) (F : Γ) : Prop :=
  Dense {γ : Γ | ∃ (n : ℕ) (i : I), γ = F^n * i.val} ∧
  ∀ n : ℕ, 0 < n → ∃ v : Γ →* Multiplicative (ZMod n),
    IsLocallyConstant v ∧ v F = Multiplicative.ofAdd 1 ∧ ∀ i : I, v i.val = 1

/-- Evaluation at the chosen Frobenius lift parametrizes unramified locally
constant cocycles by inertia invariants with some positive cyclic norm one. -/
def CyclicCocycleStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (I : Subgroup Γ) [I.Normal] (F : Γ), IsFrobeniusLift I F →
    ∀ (A : Type v) [CommGroup A] [MulDistribMulAction Γ A],
      (∀ a : A, IsLocallyConstant (fun γ : Γ => γ • a)) →
      (∀ z : Cocycle Γ A, IsLocallyConstant z.val → (∀ i : I, z.val i.val = 1) →
        z.val F ∈ fixedGroup I A ∧
          ∃ n : ℕ, 0 < n ∧ frobeniusNorm (MulDistribMulAction.toMulEquiv A F) (z.val F) n = 1) ∧
      ∀ a ∈ fixedGroup I A, ∀ n : ℕ, 0 < n →
        frobeniusNorm (MulDistribMulAction.toMulEquiv A F) a n = 1 →
        ∃! z : Cocycle Γ A, IsLocallyConstant z.val ∧ (∀ i : I, z.val i.val = 1) ∧ z.val F = a

end Langlands.Ngo.Counting
