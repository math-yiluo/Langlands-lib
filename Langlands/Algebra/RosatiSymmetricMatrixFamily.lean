import Langlands.Algebra.RosatiSymmetricMatrixPair

/-! # The symmetric cotangent dimension for a finite family of exchanged factors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.RosatiSymmetric

open Matrix

variable {K r τ : Type*} [Field K] [Fintype r]
  (p q : τ → Type*)

/-- The column space of one conjugate pair within the split representation. -/
abbrev PairColumns (t : τ) := (p t → r → K) × (q t → r → K)

/-- The split action on the finite product of pair column spaces. -/
def familyAction (a : τ → ExchangedMatrices K r) :
    Module.End K (∀ t, PairColumns (K := K) (r := r) p q t) :=
  LinearMap.pi fun t => (exchangedAction (p t) (q t) (a t)).comp (LinearMap.proj t)

local notation "V" => PairColumns (K := K) (r := r) p q
local notation "R" => familyAction (K := K) (r := r) p q
local notation "F" => forms R (I := K)
local notation "Fₜ" t => forms (exchangedAction (p t) (q t) (K := K) (r := r)) (I := K)

variable [Fintype τ] [DecidableEq τ]

private def oneFactor (t : τ) (a : ExchangedMatrices K r) : τ → ExchangedMatrices K r :=
  fun s => if s = t then a else ⟨0, 0⟩

omit [Fintype τ] in
private theorem familyAction_single (a : τ → ExchangedMatrices K r) (t : τ) (x : V t) :
    R a (Pi.single t x) = Pi.single t (exchangedAction (p t) (q t) (a t) x) := by
  ext s : 1
  change exchangedAction (p s) (q s) (a s) (Pi.single t x s) = _
  by_cases hs : s = t
  · subst s
    simp
  · simp [Pi.single_eq_of_ne hs]

private def restrictPair (b : F) (t : τ) : Fₜ t :=
  ⟨(b.1.comp (LinearMap.single K V t)).compl₂ (LinearMap.single K V t),
    ⟨fun x y => b.2.1 (Pi.single t x) (Pi.single t y), by
      intro a x y
      have h := b.2.2 (oneFactor (K := K) t a) (Pi.single t x) (Pi.single t y)
      simpa [familyAction_single, oneFactor] using h⟩⟩

private def sumPairs (b : ∀ t, Fₜ t) : (∀ t, V t) →ₗ[K] (∀ t, V t) →ₗ[K] K :=
  ∑ t, (((b t).1.comp (LinearMap.proj t)).compl₂ (LinearMap.proj t))

omit [DecidableEq τ] in
private theorem sumPairs_apply (b : ∀ t, Fₜ t) (x y : ∀ t, V t) :
    sumPairs p q b x y = ∑ t, (b t).1 (x t) (y t) := by
  simp [sumPairs, LinearMap.sum_apply]

omit [DecidableEq τ] in
private def combinePairs (b : ∀ t, Fₜ t) : F :=
  ⟨sumPairs p q b, ⟨by
    intro x y
    simp_rw [sumPairs_apply]
    exact Finset.sum_congr rfl fun t _ => (b t).2.1 (x t) (y t), by
    intro a x y
    simp_rw [sumPairs_apply]
    exact Finset.sum_congr rfl fun t _ => (b t).2.2 (a t) (x t) (y t)⟩⟩

private theorem sumPairs_single_same (b : ∀ t, Fₜ t) (t : τ) (x y : V t) :
    sumPairs p q b (Pi.single t x) (Pi.single t y) = (b t).1 x y := by
  rw [sumPairs_apply, Finset.sum_eq_single t]
  · simp
  · intro s _ hs
    simp [Pi.single_eq_of_ne hs]
  · simp

private theorem sumPairs_single_ne (b : ∀ t, Fₜ t) {s t : τ} (h : s ≠ t) (x : V s) (y : V t) :
    sumPairs p q b (Pi.single s x) (Pi.single t y) = 0 := by
  rw [sumPairs_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = s
  · subst i
    simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne hi]

variable [DecidableEq r]

omit [Fintype τ] in
private theorem offDiagonal_zero (b : F) {s t : τ} (h : s ≠ t) (x : V s) (y : V t) :
    b.1 (Pi.single s x) (Pi.single t y) = 0 := by
  have ha := b.2.2 (oneFactor (K := K) s (⟨1, 1⟩ : ExchangedMatrices K r)) (Pi.single s x) (Pi.single t y)
  have hone : exchangedAction (p s) (q s) (⟨1, 1⟩ : ExchangedMatrices K r) x = x := by
    ext <;> simp [exchangedAction, columnAction, Matrix.mulVecLin_one]
  have hzero : exchangedAction (p t) (q t) (star (⟨0, 0⟩ : ExchangedMatrices K r)) y = 0 := by
    ext <;> simp [exchangedAction, columnAction, LinearMap.pi_zero]
  rw [familyAction_single, familyAction_single] at ha
  have hleft : oneFactor (K := K) s (⟨1, 1⟩ : ExchangedMatrices K r) s = ⟨1, 1⟩ := by simp [oneFactor]
  have hright : (star (oneFactor (K := K) s (⟨1, 1⟩ : ExchangedMatrices K r))) t =
      star (⟨0, 0⟩ : ExchangedMatrices K r) := by
    change star (oneFactor (K := K) s (⟨1, 1⟩ : ExchangedMatrices K r) t) = _
    simp [oneFactor, h.symm]
  rw [hleft, hright, hone, hzero, Pi.single_zero, map_zero] at ha
  exact ha

/-- Balancing by the projector onto a conjugate pair splits the forms into independent pairs. -/
def familyFormsEquiv : F ≃ₗ[K] (∀ t, Fₜ t) where
  toFun := restrictPair p q
  invFun := combinePairs p q
  left_inv b := by
    apply Subtype.ext
    apply LinearMap.pi_ext
    intro s x
    apply LinearMap.pi_ext
    intro t y
    change sumPairs p q (restrictPair p q b) (Pi.single s x) (Pi.single t y) = _
    by_cases h : s = t
    · subst t
      rw [sumPairs_single_same]
      rfl
    · rw [sumPairs_single_ne p q (restrictPair p q b) h, offDiagonal_zero p q b h]
  right_inv b := by
    funext t
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact sumPairs_single_same p q b t x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [∀ t, Fintype (p t)] [∀ t, Fintype (q t)]
  [∀ t, DecidableEq (p t)] [∀ t, DecidableEq (q t)]

/-- The dimension of a split unitary cotangent space is the sum of the products of the paired multiplicities. -/
theorem finrank_cotangent_exchangedFamily (r₀ : r) :
    Module.finrank K (Cotangent R) = ∑ t, Fintype.card (p t) * Fintype.card (q t) := by
  let coordinates : (∀ t, Fₜ t) ≃ₗ[K] (∀ t, p t → q t → K) :=
    LinearEquiv.piCongrRight fun t => exchangedFormsEquiv (K := K) (p := p t) (q := q t) r₀
  let e := ((homEquivForms (I := K) R).trans (familyFormsEquiv p q)).trans coordinates
  have he := e.finrank_eq
  change Module.finrank K (Module.Dual K (Cotangent R)) = Module.finrank K (∀ t, p t → q t → K) at he
  let : ∀ t, Module.Free K (p t → q t → K) := fun t => Module.Free.of_divisionRing K (p t → q t → K)
  rw [Subspace.dual_finrank_eq, Module.finrank_pi_fintype] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro t _
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_fintype_fun_eq_card]

/-- A single pair of multiplicities `(n - 1, 1)` and definite pairs `(n, 0)` give rank `n - 1`. -/
theorem finrank_cotangent_distinguishedFamily (t₀ : τ) (n : ℕ) (r₀ : r) :
    Module.finrank K (Cotangent (familyAction (K := K) (r := r)
      (fun t => Fin (if t = t₀ then n - 1 else n)) (fun t => Fin (if t = t₀ then 1 else 0)))) = n - 1 := by
  rw [finrank_cotangent_exchangedFamily _ _ r₀]
  simp only [Fintype.card_fin]
  rw [Finset.sum_eq_single t₀]
  · simp
  · intro t _ ht
    simp [ht]
  · simp

end Langlands.Algebra.RosatiSymmetric
