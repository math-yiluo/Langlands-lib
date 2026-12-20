import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.Endoscopy.PinnedTwist

/-! # Continuation of Whittaker normalization in the compact model -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining Whittaker

universe u v z

/-- Transport an endomorphism of the compact model at zero to parameter `t`. -/
def flatOperator {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
    {n : ℕ} {D : BlockShape n} {π : Blocks.{u,v} T D}
    (W : induced T D π 0 ≃ₗ[ℂ] induced T D π 0) (t : Fin D.length → ℂ) :
    induced T D π t ≃ₗ[ℂ] induced T D π t :=
  ((extendParameterEquiv π 0 t).symm.trans W).trans (extendParameterEquiv π 0 t)

/-- A fixed compact model involution that is twisted equivariant along a line
of parameters with Whittaker multiplicity one preserves the Whittaker functionals
all along the line if it fixes a nonzero one at the origin. -/
def FlatWhittakerStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    {n : ℕ} (D : BlockShape n) (π : Blocks.{u,v} F.canonicalTopologicalData D)
    (s : Fin D.length → ℂ),
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    let I := fun t => (induced T D π t).representation
    let L := fun t => functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n) (I t)
    (∀ x, ψ (c x) = ψ x) →
    (∀ z : ℂ, ∃ Ω : L (z • s), Ω ≠ 0 ∧ ∀ ℓ : L (z • s), ∃ a : ℂ, ℓ = a • Ω) →
    ∀ W : induced T D π 0 ≃ₗ[ℂ] induced T D π 0, Function.Involutive W →
    (∀ (z : ℂ) g f, flatOperator W (z • s) (I (z • s) g f) =
      I (z • s) (glTwist c n hc g) (flatOperator W (z • s) f)) →
    (∃ Ω : L 0, Ω ≠ 0 ∧ ∀ f, Ω.val (W f) = Ω.val f) →
    ∀ (z : ℂ) (Ω : L (z • s)) f, Ω.val (flatOperator W (z • s) f) = Ω.val f

end Langlands.Endoscopy.TwistedGL
