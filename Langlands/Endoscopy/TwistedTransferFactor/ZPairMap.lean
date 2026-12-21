import Mathlib.Topology.Algebra.Group.Subgroup

/-! The homomorphism of extensions in a z-pair, in split coordinates on the source. -/

namespace Langlands.Endoscopy.TwistedTransferFactor

open Topology
universe u v w z

variable {W : Type u} {E : Type v} {B : Type w} [Group W] [Group E] [Group B]
  [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace B]

/-- The conditions on the map of a z-pair once the dual inclusion `i` is fixed. -/
structure IsZPairMap (p : E →* W) (q : B →* W) (i : p.ker →* B) (ξ : E →* B) : Prop where
  continuous : Continuous ξ
  over : ∀ x, q (ξ x) = p x
  restrict : ∀ h : p.ker, ξ h = i h

/-- A target section implementing the conjugation action of the source section on the kernel. -/
structure IsCompatibleSection (p : E →* W) (q : B →* W) (i : p.ker →* B)
    (c : W →* E) (d : W →* B) : Prop where
  continuous : Continuous d
  over : ∀ t, q (d t) = t
  conj : ∀ (t : W) (h k : p.ker), c t * h.val = k.val * c t → d t * i h = i k * d t

/-- Restriction to a splitting, closed embedding, and descent of the central parameter. -/
def ZPairMapStatement : Prop :=
  ∀ {W : Type u} {E : Type v} {B : Type w} [Group W] [Group E] [Group B]
    [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace B]
    [IsTopologicalGroup E] [IsTopologicalGroup B]
    (p : E →* W) (q : B →* W), Continuous p → Continuous q →
    ∀ (i : p.ker →* B), IsClosedEmbedding i → (∀ h, q (i h) = 1) →
    ∀ (c : W →* E), Continuous c → (∀ t, p (c t) = t) →
      (∀ d : W →* B, IsCompatibleSection p q i c d →
        ∃! ξ : E →* B, IsZPairMap p q i ξ ∧ ξ.comp c = d) ∧
      (∀ ξ : E →* B, IsZPairMap p q i ξ →
        IsCompatibleSection p q i c (ξ.comp c) ∧ IsClosedEmbedding ξ ∧
        ∀ {A : Type z} [Group A] [TopologicalSpace A] (π : B →* A),
          Continuous π → (∀ h, π (i h) = 1) →
          ∃! ρ : W →* A, Continuous ρ ∧ ∀ x, ρ (p x) = π (ξ x))

end Langlands.Endoscopy.TwistedTransferFactor
