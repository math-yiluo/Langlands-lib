import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! # Contraction and transfer in the splitting formula -/

namespace Langlands.Stabilization.Descent

open scoped TensorProduct Classical

universe u v

/-- Push a finitely supported family along the map of classes `p`,
applying `T` to each coefficient before summing over the fibre. -/
noncomputable def splittingPush {X Y : Type*} {D A : Type*}
    [AddCommGroup D] [Module ℂ D] [AddCommGroup A] [Module ℂ A]
    (p : X → Y) (T : D →ₗ[ℂ] A) : (X →₀ D) →ₗ[ℂ] (Y →₀ A) :=
  Finsupp.lsum ℂ (fun x => (Finsupp.lsingle (p x)).comp T)

/-- Evaluate the first factor at the weighted unit and induce the second. -/
noncomputable def splittingContract {U V A : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
    (r : U →ₗ[ℂ] ℂ) (I : V →ₗ[ℂ] A) : (U ⊗[ℂ] V) →ₗ[ℂ] A :=
  (TensorProduct.lid ℂ A).toLinearMap.comp (TensorProduct.map r I)

/-- The fixed-Levi identity in MW VII.2.4 (3)–(9). The ingredients are the
commuting square on classes, compatibility of transfer with induction,
and the two alternatives of the weighted comparison on the omitted places.
Indices `j` run over data unramified outside the larger set, with `good`
selecting those unramified outside the smaller set. -/
def SplittingTransferStatement : Prop :=
  ∀ {M G J : Type u} [Fintype J] (p : M → G) (good : J → Prop)
    (S : J → Type u) [∀ j, Fintype (S j)] (a : J → ℂ) (b : ∀ j, S j → ℂ)
    (M' : J → Type u) (G' : ∀ j, S j → Type u) (q : ∀ j, M' j → M)
    (p' : ∀ j s, M' j → G' j s) (q' : ∀ j s, G' j s → G)
    (U V A : ModuleCat.{v} ℂ) (U' V' : J → ModuleCat.{v} ℂ)
    (A' : ∀ j, S j → ModuleCat.{v} ℂ)
    (r : U →ₗ[ℂ] ℂ) (I : V →ₗ[ℂ] A) (T : ∀ j, U' j →ₗ[ℂ] U) (L : ∀ j, V' j →ₗ[ℂ] V)
    (σ : ∀ j, S j → (U' j →ₗ[ℂ] ℂ)) (I' : ∀ j s, V' j →ₗ[ℂ] A' j s)
    (H : ∀ j s, A' j s →ₗ[ℂ] A)
    (K : ∀ j, M' j →₀ (U' j ⊗[ℂ] V' j)) (D : M →₀ (U ⊗[ℂ] V)),
    (∀ j, good j → ∀ s, q' j s ∘ p' j s = p ∘ q j) →
    (∀ j, good j → ∀ s, (H j s).comp (I' j s) = I.comp (L j)) →
    (∀ j, good j → r.comp (T j) = ∑ s, b j s • σ j s) →
    (∀ j, ¬good j → r.comp (T j) = 0) →
    D = ∑ j, a j • splittingPush (q j) (TensorProduct.map (T j) (L j)) (K j) →
    (∑ j ∈ Finset.univ.filter good, a j • ∑ s, b j s •
      splittingPush (q' j s) (H j s)
        (splittingPush (p' j s) (splittingContract (σ j s) (I' j s)) (K j))) =
      splittingPush p (splittingContract r I) D

end Langlands.Stabilization.Descent
