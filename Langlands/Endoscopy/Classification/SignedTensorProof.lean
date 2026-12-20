import Langlands.Endoscopy.Classification.SignedTensor
import Langlands.Endoscopy.Tempered.SignedCyclesProof

noncomputable section
namespace Langlands.Endoscopy.Classification.SignedTensor
open scoped TensorProduct
open Tempered
universe b i g r

variable {I : Type i} {B : Type b} {V : B → Type r}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]

private theorem slot_apply (T : ∀ a, V a ≃ₗ[ℂ] V a) {a b : B} (h : a = b) (e : ZMod 2)
    (x : V a) : slot T h e x = entry (fun a => ⇑(T a)) h e x := by
  cases h
  by_cases he : e = 0 <;> simp [slot, entry, flipBy, he]

/-- On pure tensors, the inverse permutation selects the source of each entry. -/
theorem action_tprod (d : I → B) (T : ∀ a, V a ≃ₗ[ℂ] V a)
    (σ : Equiv.Perm I) (h : ∀ j, d (σ j) = d j) (ε : I → ZMod 2) (x : ∀ j, V (d j)) :
    action d T σ h ε (⨂ₜ[ℂ] j, x j) =
      ⨂ₜ[ℂ] j, entry (fun a => ⇑(T a)) (source h j) (ε j) (x (σ.symm j)) := by
  simp only [action, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
    PiTensorProduct.congr_tprod, slot_apply]

/-- Transported involutions compose across two equalities of labels. -/
theorem entry_add {X : B → Type*} (θ : ∀ b, X b → X b) {a b c : B}
    (h : a = b) (k : b = c) (hi : Function.Involutive (θ c)) (e f : ZMod 2) (x : X a) :
    entry θ (h.trans k) (e + f) x = entry θ k e (entry θ h f x) := by
  cases h
  cases k
  exact (flipBy_flipBy hi e f x).symm

private theorem entry_intertwine {H : B → Type g} [∀ a, Group (H a)]
    (T : ∀ a, V a ≃ₗ[ℂ] V a) (π : ∀ a, Representation ℂ (H a) (V a))
    (θ : ∀ a, H a → H a) {a b : B} (h : a = b) (e : ZMod 2)
    (hi : ∀ g x, T b (π b g x) = π b (θ b g) (T b x)) (m : H a) (x : V a) :
    entry (fun a => ⇑(T a)) h e (π a m x) =
      π b (entry θ h e m) (entry (fun a => ⇑(T a)) h e x) := by
  cases h
  by_cases he : e = 0 <;> simp [entry, flipBy, he, hi]

/-- The signed action respects multiplication and transports the external tensor action. -/
theorem signedTensor : SignedTensorStatement := by
  intro I _ B d V _ _ T hi
  constructor
  · intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod a x =>
      rw [map_smul]
      erw [action_tprod d T 1 (fun _ => rfl) 0 x]
      congr 2
    | add x y hx hy => rw [map_add, hx, hy]
  intro σ h ε
  constructor
  · intro τ k δ z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod a x =>
      simp only [map_smul]
      erw [action_tprod d T (σ * τ) _ _ x, action_tprod d T τ k δ x, action_tprod d T σ h ε]
      congr 2
      funext j
      exact entry_add (fun a => ⇑(T a)) (source k (σ.symm j)) (source h j) (hi j)
        (ε j) (δ (σ.symm j)) (x (τ.symm (σ.symm j)))
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro H _ π θ ht m z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod a x =>
      simp only [map_smul, action_tprod, FiniteTensor.external_tprod]
      congr 2
      funext j
      exact entry_intertwine T π θ (source h j) (ε j) (ht j) (m (σ.symm j)) (x (σ.symm j))
    | add x y hx hy => simp only [map_add, hx, hy]

end Langlands.Endoscopy.Classification.SignedTensor
