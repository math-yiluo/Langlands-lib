import Langlands.Stabilization.Descent.GeometricCoefficients

/-! # Inertia in the parameter construction of MW VII.6.4 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter GeometricCoefficients Global

/-- The part of the simply connected covering and torus maps needed at inertia.
`A` models the covering torus, `C` the covering dual group. -/
structure InertiaCover {W : Type} [Group W] (L : TwistedMatrixLGroup W)
    (A C : Type) [CommGroup A] [Group C] [TopologicalSpace C] where
  j : A →* C
  π : C →ₜ* ComplexGL L.n
  dual : ∀ y, π y ∈ L.dual
  τ : A →* A
  θ : C →* C
  torus : ∀ y, θ (j y) = j (τ y)
  equivariant : ∀ y, π (θ y) = L.twist * π y * L.twist⁻¹
  connected : ∀ a, IsPreconnected {y | j a * θ y = y * j a}

/-- A pointwise lift of the comparison with the inertia class. The cochain
is compared modulo the connected fixed torus and `s` modulo the centre. -/
structure InertiaLift {W : Type} [Group W] {L : TwistedMatrixLGroup W}
    {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C]
    (P : InertiaCover L A C) (T : Subgroup (ComplexGL L.n)) (s t r : ComplexGL L.n) where
  n : C
  image : P.π n = r
  fixed : P.θ n = n
  σ : A →* A
  action : ∀ a, P.j (σ a) = n * P.j a * n⁻¹
  commute : ∀ a, P.τ (σ a) = σ (P.τ a)
  s' : A
  t' : A
  relation : t' * (P.τ t')⁻¹ = σ s' * s'⁻¹
  x : A
  second : ∃ z ∈ center L.toMatrixLGroup, s = z * P.π (P.j (s' * (x * (P.τ x)⁻¹)))
  first : t⁻¹ * P.π (P.j (t' * (σ x * x⁻¹))) ∈
    connectedComponentIn {y | y ∈ T ∧ L.twist * y = y * L.twist} 1

/-- The inertia step (4) for actual global data with the indicated lifts. -/
def DescentInertiaStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (X : Triplet F) (V : Finset (Place F))
    (G : X.Datum) (T : Subgroup (ComplexGL X.L.n)) (s : ComplexGL X.L.n)
    (t r : X.base.W → ComplexGL X.L.n), T ≤ X.L.dual → (∀ y ∈ T, s * y = y * s) →
    G.datum.s = s * X.L.twist → (∀ w, ((t w)⁻¹ * r w, w) ∈ G.datum.group) →
    ∀ {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C]
      (P : InertiaCover X.L A C),
      (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → ∀ w ∈ X.base.weilInertia v,
        let u := X.base.localization (.inr v) w
        Nonempty (InertiaLift P T s (t u) (r u))) →
      X.UnramifiedOutside G V

end Langlands.Stabilization.Descent
