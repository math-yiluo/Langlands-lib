import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalDualWitnessPullback

/-! # Addition and pullback of rational polarizations -/

open CategoryTheory AlgebraicGeometry

universe u

set_option autoImplicit false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

/-- A rational map with a positive integral multiple represented by an actual polarization. -/
def DualWitness.IsRationalPolarization (P : Prerequisites.{u}) {S : Scheme.{u}}
    {A : AbelianScheme S} (W : DualWitness A) (f : Hom0 A (W.dual P)) : Prop :=
  ∃ (d : ℕ) (μ : A ⟶ W.dual P), 0 < d ∧ W.IsPolarization P μ ∧ homToHom0 μ = (d : ℚ) • f

/-- Over an algebraically closed field, the rational polarization cone is closed under
addition and under pullback by rational automorphisms. -/
def RationalPolarizationLawsStatement : Prop :=
  ∀ (P : Prerequisites.{u}) (k : Type u) [Field k] [IsAlgClosed k]
    (A : AbelianScheme (Spec (CommRingCat.of k))) (W : DualWitness A)
    (f : Hom0 A (W.dual P)), W.IsRationalPolarization P f →
    (∀ g : Hom0 A (W.dual P), W.IsRationalPolarization P g →
      W.IsRationalPolarization P (f + g)) ∧
    ∀ e : Rationalization.of A ≅ Rationalization.of A,
      W.IsRationalPolarization P (W.rationalPullback P W e.hom f)

end Langlands.AbelianScheme.PolarizedFiniteLevel
