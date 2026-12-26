import Langlands.Stabilization.Descent.DescentProjection
import Langlands.Topology.ComplexCharacterExtension

/-! # Local parameter conditions and the three global restrictions -/

namespace Langlands.Stabilization.Descent

open scoped RestrictedProduct

universe u

namespace DescentParameters

variable {P S A : Type u} [CommGroup P] [CommGroup S] [CommGroup A]
  {W : Type u} {X : W → Type u} [∀ w, CommGroup (X w)]

/-- The parameter fibre of VII.6.4. `Z w` is the image of the inertia map ϕ at w. -/
def fibre (p₁ : P →* S) (p₂ : P →* A) (r : ∀ w, P →* X w) (Z : ∀ w, Subgroup (X w))
    (s : S) (a : A) : Set P := {z | p₁ z = s ∧ p₂ z = a ∧ ∀ w, r w z ∈ Z w}

/-- The homogeneous subgroup P₀ of VII.6.6. -/
def homogeneous (p₁ : P →* S) (p₂ : P →* A) (r : ∀ w, P →* X w)
    (Z : ∀ w, Subgroup (X w)) : Subgroup P :=
  p₁.ker ⊓ p₂.ker ⊓ ⨅ w, (Z w).comap (r w)

end DescentParameters

open DescentParameters DescentDiagram

/-- Local tests on the second and third factors suffice for the character
criterion of VII.7.9 and the annihilator description in VII.6.6. -/
def DescentParametersStatement : Prop :=
  ∀ (V W : Type u) [DecidableEq V] [DecidableEq W]
    (G : V → Type u) [∀ v, CommGroup (G v)] [∀ v, TopologicalSpace (G v)]
    (K : ∀ v, Subgroup (G v)) (H : W → Type u) [∀ w, CommGroup (H w)] [∀ w, TopologicalSpace (H w)]
    (Q₁ Q₂ Q : Type u) [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q]
    (π : (Πʳ v, [G v, K v]) →* Q₂) (q₁ : Q₁ →ₜ* Q) (q₂ : Q₂ →ₜ* Q) (q₃ : (∀ w, H w) →ₜ* Q)
    (P S A : Type u) [CommGroup P] [CommGroup S] [CommGroup A]
    (p₁ : P →* S) (p₂ : P →* A) (X : W → Type u) [∀ w, CommGroup (X w)]
    (r : ∀ w, P →* X w) (Z : ∀ w, Subgroup (X w))
    (dual : P →* (Q →ₜ* ℂˣ)) (d₁ : S →* (Q₁ →* ℂˣ)) (d₂ : ∀ v, A →* (G v →* ℂˣ)),
    Continuous π → Function.Surjective π → Function.Injective d₁ →
    (∀ a b, (∀ v, d₂ v a = d₂ v b) → a = b) →
    (∀ z x, dual z (q₁ x) = d₁ (p₁ z) x) →
    (∀ z v x, dual z (q₂ (π (RestrictedProduct.mulSingle K v x))) = d₂ v (p₂ z) x) →
    (∀ z w, r w z ∈ Z w ↔ ∀ x, dual z (q₃ (Pi.mulSingle w x)) = 1) →
    (∀ z, z ∈ homogeneous p₁ p₂ r Z ↔ imageGroup q₁ q₂ q₃ ≤ (dual z).toMonoidHom.ker) ∧
    ∀ (s : S) (a : A) (ω₁ : Q₁ →ₜ* ℂˣ) (ω₂ : Q₂ →ₜ* ℂˣ),
    ω₁.toMonoidHom = d₁ s → (∀ v x, ω₂ (π (RestrictedProduct.mulSingle K v x)) = d₂ v a x) →
    (∀ z, z ∈ fibre p₁ p₂ r Z s a ↔
      (dual z).toMonoidHom.comp q₁.toMonoidHom = ω₁.toMonoidHom ∧
      (dual z).toMonoidHom.comp q₂.toMonoidHom = ω₂.toMonoidHom ∧
      (dual z).toMonoidHom.comp q₃.toMonoidHom = 1) ∧
    (∀ z₀ ∈ fibre p₁ p₂ r Z s a, ∀ z, z ∈ fibre p₁ p₂ r Z s a ↔ z / z₀ ∈ homogeneous p₁ p₂ r Z)

end Langlands.Stabilization.Descent
