import Langlands.Endoscopy.Tempered.SignedCyclesStatement
import Langlands.Representation.Tensor.Finite
import Mathlib.Basic.Complex.Basic

/-! # Signed permutations on tensors with repeated block labels -/

noncomputable section
namespace Langlands.Endoscopy.Classification.SignedTensor
open scoped TensorProduct
open Tempered
universe b i g r

/-- The source of the entry at `j` has the same label. -/
theorem source {I : Type i} {B : Type b} {d : I → B} {σ : Equiv.Perm I}
    (h : ∀ j, d (σ j) = d j) (j : I) : d (σ.symm j) = d j := by
  simpa using (h (σ.symm j)).symm

/-- Transport along equality of labels, then twist at the destination. -/
def entry {B : Type b} {X : B → Type*} (θ : ∀ b, X b → X b)
    {a b : B} (h : a = b) (e : ZMod 2) (x : X a) : X b :=
  flipBy (θ b) e (h ▸ x)

variable {I : Type i} {B : Type b} {V : B → Type r}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]

/-- Linear equivalence on one entry, with the same normalization at repeated labels. -/
def slot (T : ∀ a, V a ≃ₗ[ℂ] V a) {a b : B} (h : a = b) (e : ZMod 2) :
    V a ≃ₗ[ℂ] V b := by
  cases h
  exact if e = 0 then LinearEquiv.refl ℂ _ else T a

/-- Permute the tensor factors and apply the selected involutions. -/
def action (d : I → B) (T : ∀ a, V a ≃ₗ[ℂ] V a)
    (σ : Equiv.Perm I) (h : ∀ j, d (σ j) = d j) (ε : I → ZMod 2) :
    (⨂[ℂ] j, V (d j)) ≃ₗ[ℂ] (⨂[ℂ] j, V (d j)) :=
  (PiTensorProduct.reindex ℂ (fun j => V (d j)) σ).trans
    (PiTensorProduct.congr fun j => slot T (source h j) (ε j))

/-- Composition and equivariance for the signed tensor of individual twists.
The involution and intertwining conditions are needed only at labels that occur. -/
def SignedTensorStatement : Prop :=
  ∀ {I : Type i} [Fintype I] {B : Type b} (d : I → B) {V : B → Type r}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
    (T : ∀ a, V a ≃ₗ[ℂ] V a), (∀ j, Function.Involutive (T (d j))) →
    (∀ z, action d T 1 (fun _ => rfl) 0 z = z) ∧
    ∀ (σ : Equiv.Perm I) (h : ∀ j, d (σ j) = d j) (ε : I → ZMod 2),
    (∀ (τ : Equiv.Perm I) (k : ∀ j, d (τ j) = d j) (δ : I → ZMod 2) z,
      action d T (σ * τ) (fun j => (h (τ j)).trans (k j)) (fun j => ε j + δ (σ.symm j)) z =
        action d T σ h ε (action d T τ k δ z)) ∧
    ∀ {H : B → Type g} [∀ a, Group (H a)] (π : ∀ a, Representation ℂ (H a) (V a))
      (θ : ∀ a, H a → H a),
      (∀ j g x, T (d j) (π (d j) g x) = π (d j) (θ (d j) g) (T (d j) x)) →
      ∀ (m : ∀ j, H (d j)) z,
      action d T σ h ε (FiniteTensor.external (fun j => π (d j)) m z) =
        FiniteTensor.external (fun j => π (d j))
          (fun j => entry θ (source h j) (ε j) (m (σ.symm j))) (action d T σ h ε z)

end Langlands.Endoscopy.Classification.SignedTensor
