import Langlands.Shimura.PEL.HarrisKottwitzMatrixPlaceTests
import Langlands.Shimura.PEL.HarrisKottwitzWeylQuotient
import Langlands.Representation.Archimedean.LowerVermaShiftedCharacter

/-! # Harish-Chandra's discrete-series count for the one-place Harris matrix packet

See `HarrisOnePlaceDiscreteSeriesStatement.md`.
-/

noncomputable section

open MeasureTheory Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe a h

/-- Harish-Chandra's classification for the group `HarrisUnitaryGroup n Unit ()` of signature
`(n - 1, 1)`. Fix a Haar measure, a nonzero complex vector space with a Lie action `ξ`, and an
antitone integral weight `wt`. Suppose that each central scalar `t • 1` acts through `η` by
`t ^ ∑ p, wt p`, and that the centre of the enveloping algebra acts on the space of `ξ`, through
the index-reversing matrix place, by the lower Verma character of the reversed weight. Then the
bounded equivalence classes of matrix packet members are in bijection with the real Weyl
cosets. -/
def HarrisOnePlaceDiscreteSeriesStatement : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) {V₀ : Type a} [AddCommGroup V₀] [Module ℂ V₀] [Nontrivial V₀]
    (μ : Measure ↥(HarrisUnitaryGroup n Unit ())) [μ.IsHaarMeasure]
    (η : Subgroup.center ↥(HarrisUnitaryGroup n Unit ()) →* ℂˣ)
    (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ V₀) (wt : Fin n → ℤ),
    Antitone wt →
    (∀ (t : Circle) (z : Subgroup.center ↥(HarrisUnitaryGroup n Unit ())),
      (z.val.val : Unit → Matrix (Fin n) (Fin n) ℂ) () = (t : ℂ) • 1 →
        η z = Circle.toUnits t ^ (∑ p, wt p)) →
    (∀ z : VermaGL.center n,
      UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (harrisMatrixPlaceLie n Unit ())) z =
        VermaShifted.character n (fun p => (wt p.rev : ℂ)) z • 1) →
    Nonempty (HarrisMatrixPacketClasses.{0,a,h} n Unit () μ η ξ ≃ HarrisWeylQuotient () hn)

end Langlands.Shimura.KottwitzReal
