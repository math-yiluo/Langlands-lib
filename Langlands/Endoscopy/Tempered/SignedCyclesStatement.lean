import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

noncomputable section

namespace Langlands.Endoscopy.Tempered

universe i x a

/-- Apply the involution for a negative sign. -/
def flipBy {X : Type x} (θ : X → X) (e : ZMod 2) (x : X) : X :=
  if e = 0 then x else θ x

/-- The output at `i` takes the input at `σ i`, then applies the sign at `i`. -/
def signedAction {I : Type i} {X : Type x} (θ : X → X) (σ : Equiv.Perm I)
    (ε : I → ZMod 2) (f : I → X) : I → X :=
  fun i => flipBy θ (ε i) (f (σ i))

/-- Cycles of a signed permutation, with a change of coordinates on each
occurrence and a single resulting sign per cycle. -/
structure CycleCoordinates (I : Type i) where
  n : ℕ
  m : Fin n → ℕ
  pos : (Σ j, Fin (m j + 1)) ≃ I
  change : ∀ j, Fin (m j + 1) → ZMod 2
  sign : Fin n → ZMod 2

/-- In the new coordinates the first occurrence keeps its original label. -/
def CycleCoordinates.read {I : Type i} (C : CycleCoordinates I)
    {X : Type x} (θ : X → X) (f : I → X) (j : Fin C.n) (k : Fin (C.m j + 1)) : X :=
  flipBy θ (C.change j k) (f (C.pos ⟨j,k⟩))

/-- Composition, finite order and cyclic coordinates for signed permutations
with an involution on the block labels as well as on the individual entries. -/
def SignedCyclesStatement : Prop :=
  ∀ {I : Type i} [Fintype I] (σ : Equiv.Perm I) (ε : I → ZMod 2),
    ∃ (C : CycleCoordinates I) (l : ℕ), 0 < l ∧
      (∀ j, C.change j 0 = 0 ∧ C.sign j = ∑ k, ε (C.pos ⟨j,k⟩)) ∧
      (∀ j k, σ (C.pos ⟨j,k⟩) = C.pos ⟨j,finRotate (C.m j + 1) k⟩) ∧
      (∀ (d : I → ZMod 2), (∀ i, d (σ i) = d i) →
        ∑ i, ε i * d i = ∑ j, C.sign j * d (C.pos ⟨j,0⟩)) ∧
      (∀ {X : Type x} (θ : X → X), Function.Involutive θ →
        ∀ f : I → X, (signedAction θ σ ε)^[l] f = f ∧
          (∀ (τ : Equiv.Perm I) (δ : I → ZMod 2),
            signedAction θ τ δ (signedAction θ σ ε f) =
              signedAction θ (σ * τ) (fun i => δ i + ε (τ i)) f) ∧
          ∀ j k, C.read θ (signedAction θ σ ε f) j k =
            if k = Fin.last (C.m j) then flipBy θ (C.sign j) (C.read θ f j 0)
            else C.read θ f j (finRotate (C.m j + 1) k)) ∧
      ∀ {A : Type a} (D : A → A), Function.Involutive D →
        ∀ b : I → A, signedAction D σ ε b = b →
          ∀ j, (∀ k, C.read D b j k = b (C.pos ⟨j,0⟩)) ∧
            (C.sign j ≠ 0 → D (b (C.pos ⟨j,0⟩)) = b (C.pos ⟨j,0⟩))

end Langlands.Endoscopy.Tempered
