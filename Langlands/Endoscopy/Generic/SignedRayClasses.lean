import Langlands.Endoscopy.Generic.SignedNormFiber
import Langlands.Endoscopy.Tempered.CycleDescentStatement

/-! # Rational twisted classes meeting an exponential chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered NormedSpace MulAction TraceFormula
universe h b r a

/-- At a common nonzero exponential scale, the fixed-group Lie transversal
indexes exactly the rational twisted classes meeting the given chart. -/
def SignedRayClassesStatement : Prop :=
  ∀ {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E]
    [ProperSpace E] [CompleteSpace E] (n : ℕ),
    let G := GeneralLinear n E
    ∀ (θ : MulAut G), Function.Involutive θ →
    ∀ {H : Type h} [Group H] {T : Type} [MulAction H T] (ι : H →* G)
      (i : T → Matrix (Fin n) (Fin n) E),
      (∀ p, θ p = p ↔ ∃ h, ι h = p) → Function.Injective i →
      (∀ h w, i (h • w) = (ι h).val * i w * ((ι h)⁻¹).val) →
      ∀ {I : Type b} {R : I → Type r} (N : I → G → Prop) (rep : ∀ γ, R γ → G) (γ : I),
        IsClassSystem θ.toMonoidHom N rep →
        (∀ x, N γ x → (x * θ x).val.charpoly.Separable → ∀ y,
          N γ y ↔ (y * θ y).val.charpoly = (x * θ x).val.charpoly) →
        ∀ (c : Eˣ) (V : Set T) (g : T → G) (v : T) {J : Type a} (z : J → T),
          (∀ w ∈ V, θ (g w) = g w ∧ (g w).val = exp (c • i w)) →
          v ∈ V → N γ (g v) → (i v).charpoly.Separable → (∀ j, z j ∈ V) →
          (∀ j l, z j ∈ orbit H (z l) → j = l) →
          (∀ w, (∃ q : G, i w = q.val * i v * (q⁻¹).val) ↔ ∃ j, w ∈ orbit H (z j)) →
          (∀ k, let y := rep γ k
            (y * θ y).val.charpoly = (g v ^ 2).val.charpoly ∧ (y * θ y).val.charpoly.Separable) ∧
          (∀ w ∈ V, N γ (g w) ↔ ∃ j, w ∈ orbit H (z j)) ∧
          ∃ (idx : J ↪ R γ) (p : J → G),
            (∀ j, (p j)⁻¹ * rep γ (idx j) * θ (p j) = g (z j)) ∧
            ∀ k w, w ∈ V → (IsTwistedConjugate ⊤ θ.toMonoidHom (rep γ k) (g w) ↔
              ∃ j, idx j = k ∧ w ∈ orbit H (z j))

end Langlands.Endoscopy.Generic
