import Langlands.AlgebraicGeometry.Modules.DerivedSections
import Langlands.AlgebraicGeometry.Picard.Ample
import Langlands.AlgebraicGeometry.Picard.LineBundleInverse
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Vanishing of `H¹` of very negative powers of an ample line bundle -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.Picard

/-- Enriques–Severi–Zariski vanishing in degree one for the structure sheaf of a smooth
proper connected scheme of dimension at least two (special case of Stacks, Lemma 33.48.2).
Let `K` be an algebraically closed field, `f : X ⟶ Spec K` smooth of relative dimension
`d + 2` and proper with `X` connected, and `L` an ample line bundle on `X`. Then
`H¹(X, L⁻ᵐ)` vanishes for all sufficiently large `m`, where `L⁻ᵐ` is the `m`-th tensor
power of the chosen inverse `L.inverse`. -/
def AmpleInverseFirstCohomologyVanishingStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of K)) (d : ℕ),
    SmoothOfRelativeDimension (d + 2) f → IsProper f → ConnectedSpace X →
      ∀ L : LineBundle X, L.IsAmple →
        ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
          IsZero ((Langlands.AlgebraicGeometry.Modules.DerivedSections.relativeCohomology f 1).obj
            (Langlands.Scheme.Modules.tensorPow L.inverse.obj m))

end Langlands.AlgebraicGeometry.Picard
