import Langlands.Stabilization.Descent.DescentRestriction

/-! # Inertia coordinates of an unramified global datum in MW VII.6.4 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter

namespace InertiaDiagram

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {R : DescentChart L} {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C]
  {P : InertiaCover L A C} {I : Type} [Group I] {f : I →* W}

/-- Cover the neutral twisted centralizer modulo the connected fixed torus,
with the full inverse image of the torus in the cover. -/
structure Covers (D : InertiaDiagram R P f) (s : R.T) : Prop where
  torus : ∀ y, P.π y ∈ R.j.range → y ∈ P.j.range
  injective : Function.Injective P.j
  fixed : ∀ a, R.p (D.k a) = R.p s →
    ∀ g ∈ connectedComponentIn {g | g ∈ L.dual ∧
      R.j s * L.twist * g = g * (R.j s * L.twist)} 1,
      ∃ (z : R.T) (y : C), R.q z = 1 ∧ P.j a * P.θ y = y * P.j a ∧ g = R.j z * P.π y

end InertiaDiagram

/-- An unramified presented datum supplies compatible covering coordinates.
The same presentation computes the connecting cocycle before localization. -/
def DescentForwardStatement : Prop :=
  ∀ {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {ι : Type} {V : ι → Type} [∀ i, Group (V i)] [∀ i, TopologicalSpace (V i)]
    {c : W → ComplexGL L.n} {loc : ∀ i, V i →ₜ* W}
    (R : DescentChart L) (G : GlobalEndoscopicDatum L c loc) (d : R.Presentation G),
    R.obstruction d.t d.s = G.cocycle ∧
    ∀ {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] (P : InertiaCover L A C)
      {I : Type} [Group I] (f : I →* W) (D : InertiaDiagram R P f), D.Covers d.s →
      (∀ w, (1, f w) ∈ G.datum.group) →
      ∃ (a : A) (v : I → A), (∀ w, v w * (P.τ (v w))⁻¹ = D.ρ w a * a⁻¹) ∧
        R.p d.s = R.p (D.k a) ∧ ∀ w, R.q (d.t (f w)) = R.q (D.k (v w))

end Langlands.Stabilization.Descent
