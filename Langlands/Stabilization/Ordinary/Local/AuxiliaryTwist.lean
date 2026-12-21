import Langlands.Endoscopy.Data.Basic
import Mathlib.Topology.Algebra.Group.Units

/-! # The central twist from comparison of two normalizer lifts -/

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Ordinary.Local

universe u v

/-- The descent of the inverse square in Arthur III, Lemma 6.2. The two
normalizer lifts have multiplication errors in the two-torsion of the torus.
The root signs on the Weil section and the comparison on Weyl generators
are explicit inputs. The resulting automorphism fixes the dual group. -/
def AuxiliaryTwistStatement : Prop :=
  ∀ (W : Type u) [Group W] [TopologicalSpace W] (L : MatrixLGroup W)
    (T : Subgroup (ComplexGL L.n)), T ≤ L.dual →
    (∀ a ∈ T, ∀ b ∈ T, Commute a b) →
    ∀ (R : Set (T →* ℂˣ)), (∀ t : T, (∀ α ∈ R, α t = 1) → t.val ∈ center L) →
    ∀ (X : Type v) [Group X] (p : X →* W) (σ : W →* X), (∀ w, p (σ w) = w) →
    ∀ (S : Set X), Subgroup.closure S = p.ker →
    ∀ (n n' : X → ComplexGL L.n),
      (∀ x, (n' x, p x) ∈ L.group) →
      (∀ x, ∀ t ∈ T, n' x * t * (n' x)⁻¹ ∈ T) →
      (∀ x y, ∃ a ∈ T, a ^ 2 = 1 ∧ n x * n y = a * n (x * y)) →
      (∀ x y, ∃ a ∈ T, a ^ 2 = 1 ∧ n' x * n' y = a * n' (x * y)) →
      let β := fun x => n' x * (n x)⁻¹
      ∀ (hβ : ∀ x, β x ∈ T), Continuous (β ∘ σ) →
      (∀ w, ∀ α ∈ R, (α ⟨β (σ w), hβ _⟩) ^ 2 = 1) →
      (∀ s ∈ S, β s ^ 2 = 1) →
      ∃ z : W → ComplexGL L.n, IsCocycle L z ∧
        (∀ x, z (p x) = (β x ^ 2)⁻¹) ∧
        (∀ x, ∀ c ∈ T, z (p x) * β x * c⁻¹ = (β x * c)⁻¹) ∧
        ∃ e : L.group ≃ₜ* L.group,
          (∀ x, (e x).val = (z x.val.2 * x.val.1, x.val.2)) ∧
          (∀ g : L.dual, e (L.includeDual g) = L.includeDual g)

end Langlands.Stabilization.Ordinary.Local
