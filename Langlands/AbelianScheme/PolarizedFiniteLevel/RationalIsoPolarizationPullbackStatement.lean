import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalPolarizationLawsStatement

/-! # Pullback of rational polarizations along rational isomorphisms -/

open CategoryTheory AlgebraicGeometry

universe u

set_option autoImplicit false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

/-- A rational isomorphism of abelian varieties over an algebraically closed field
pulls a rational polarization back to one for the chosen dual of the source. -/
def RationalIsoPolarizationPullbackStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (P : Prerequisites.{u})
    (A B : AbelianScheme (Spec (CommRingCat.of k))) (WA : DualWitness A) (WB : DualWitness B)
    (e : Rationalization.of A ≅ Rationalization.of B) (f : Hom0 B (WB.dual P)),
    WB.IsRationalPolarization P f →
      WA.IsRationalPolarization P (WA.rationalPullback P WB e.hom f)

end Langlands.AbelianScheme.PolarizedFiniteLevel
