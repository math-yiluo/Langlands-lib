import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Rational.Characters

/-! # Fixed torus points modulo the centre -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
universe u

/-- On a pinned torus each fixed point is a product of successive translates,
up to a central factor. The length may be any positive integer. -/
def FixedTorusFactorStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (P : SplitPinning G) (a : P.Iso P) (n : ℕ), 0 < n →
    let f := rationalPoints.map (CommGroupScheme.groupHom a.torusIso.hom)
    ∀ t, f t = t → ∃ u, rationalPoints.map P.inclusion
      (t * (∏ i ∈ Finset.range n, f^[i] u)⁻¹) ∈ Subgroup.center (rationalPoints G)

end Langlands.Endoscopy.MW
