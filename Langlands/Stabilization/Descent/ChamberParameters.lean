import Langlands.Stabilization.Descent.StableParameters

/-! # Fixing the positive system in the parameters of MW VII.1.1 -/

noncomputable section

namespace Langlands.Stabilization.Descent.StableParameters

open Field

variable {k : Type} [Field k] {C : Coordinates k}

/-- Pinned actions on the restricted roots, with a positive system for
each parameter. The connected Weyl group adjusts transported chambers
simply transitively at the target. -/
structure Chambers (C : Coordinates k) where
  positive : C.Mu → Set C.Root
  weyl : C.W →* Equiv.Perm C.Root
  galois : absoluteGaloisGroup k →* Equiv.Perm C.Root
  compatible : ∀ σ w i, galois σ (weyl w i) = weyl (C.gal σ w) (galois σ i)
  based : ∀ σ m, galois σ '' positive m = positive (C.base σ m)
  fixed : ∀ m a, a ∈ C.central m → C.act a m = m
  equivariant : ∀ σ m a, a ∈ C.central m → C.gal σ a ∈ C.central (C.base σ m)
  adjust : ∀ m w, ∃! a : C.central m,
    weyl (a.val * w) '' positive (C.act w⁻¹ m) = positive m

namespace Chambers

variable (H : Chambers C)

def Carries (w : C.W) (m n : C.Mu) : Prop :=
  C.act w m = n ∧ H.weyl w '' H.positive m = H.positive n

/-- Condition (2) after the pinned Galois action. -/
def Normalized (p : Pair C) : Prop :=
  ∀ σ, H.Carries (p.omega σ) (C.base σ p.mu) p.mu

/-- Representatives over a class, before quotienting by conjugacy. -/
def fibre (z : Stab C) : Set (Pair C) := {p | H.Normalized p ∧ p.classOf = z}

end Chambers

/-- Equation (3) of VII.1.1, using left multiplication by the Weyl
group of the connected centralizer. -/
def ChamberParametersStatement : Prop :=
  ∀ (k : Type) [Field k] (C : Coordinates k) (H : Chambers C),
    (∀ p q : Pair C, p.classOf = q.classOf ↔ Related p q) ∧
    (∀ p : Pair C, ∃! q : Pair C, H.Normalized q ∧ q.mu = p.mu ∧
      ∀ σ, q.omega σ * (p.omega σ)⁻¹ ∈ C.central p.mu) ∧
    (∀ z : Stab C, (H.fibre z).Nonempty) ∧
    ∀ p : Pair C, (∀ w, C.act w p.mu = p.mu) → C.central p.mu = ⊤ →
      ∃ q : Pair C, H.fibre p.classOf = {q} ∧ q.mu = p.mu ∧ ∀ σ, q.omega σ = 1

end Langlands.Stabilization.Descent.StableParameters
