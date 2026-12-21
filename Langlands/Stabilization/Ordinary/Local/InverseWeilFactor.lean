import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Inverse χ-data and the comparison cocycle for the Weil factor -/

namespace Langlands.Stabilization.Ordinary.Local

universe u v w x y

/-- For two toral lifts expressed by the Langlands–Shelstad products, inverse
χ-data and the inverse square correction give homomorphisms whose quotient
cocycle is the inverse. The last conclusion applies to evaluation at a torus
point via the local Langlands pairing. -/
def InverseWeilFactorStatement : Prop :=
  ∀ (W : Type u) [Group W] [TopologicalSpace W]
    (T : Type v) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
    [MulDistribMulAction W T] (H : Type w) [Group H] (ι : T →* H), Function.Injective ι →
    ∀ (C : Subgroup (W → T)),
      (∀ c : W → T, c ∈ C ↔ Continuous c ∧ ∀ g h, c (g * h) = c g * g • c h) →
    ∀ (I : Type x) [Fintype I] (U : I → Type y) [∀ i, Group (U i)]
      (v : ∀ i, W → U i) (χ : ∀ i, U i →* ℂˣ)
      (D D' : I → ℂˣ →* T) (s s' : W → T),
      (∀ w, s w ^ 2 = 1) → (∀ w, s' w ^ 2 = 1) →
      let r := fun (E : I → ℂˣ →* T) (t : W → T) (ψ : ∀ i, U i →* ℂˣ) (w : W) =>
        t w * ∏ i, E i (ψ i (v i w))
      Continuous (r D s χ) → Continuous (r D' s' χ) →
      ∀ (n n' z : W → H) (b : W → T), Continuous b →
        (∀ w t, n w * ι t * (n w)⁻¹ = ι (w • t)) →
        (∀ g h, (n g * n h * (n (g * h))⁻¹) ^ 2 = 1) →
        (∀ w, ι (b w) = n' w * (n w)⁻¹) → (∀ w, z w = (ι (b w) ^ 2)⁻¹) →
        ∀ (ξ ξ' : W →* H), (∀ w, ξ w = ι (r D s χ w) * n w) →
          (∀ w, ξ' w = ι (r D' s' χ w) * n' w) →
          ∃ (η η' : W →* H) (a a' : C),
            (∀ w, η w = ι (r D s χ⁻¹ w) * n w) ∧
            (∀ w, η' w = z w * ι (r D' s' χ⁻¹ w) * n' w) ∧
            (∀ w, ξ' w = ι (a.val w) * ξ w) ∧
            (∀ w, η' w = ι (a'.val w) * η w) ∧
            a' = a⁻¹ ∧ ∀ δ : C →* ℂˣ, δ a' = (δ a)⁻¹

end Langlands.Stabilization.Ordinary.Local
