import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.FixedWeil
import Langlands.GroupScheme.AffineWeilTorusAdjunction
import Langlands.Representation.NormLattice

/-! # Toric rank on a transitive geometric fibre -/

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.FixedWeil

/-- For a transitive geometric fibre, the toric rank of the fixed Weil restriction
is the rank of the image of the norm for a point stabilizer. -/
def RankStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K]
    (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B]
    (X : Type u) [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X]
    (W : Type v) [Group W] [Finite W]
    (ρ : W →* (B →ₐ[R] B)) (τ : W →* (X ≃ₗ[ℤ] X))
    (H : Subgroup W) (p : B →ₐ[R] K),
    (∀ w, (∀ z, p (ρ w z) = p z) ↔ w ∈ H) →
    (∀ q : B →ₐ[R] K, ∃ w, ∀ z, q z = p (ρ w z)) →
    ∀ (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left],
      (G.affinePointFunctor ≅ AffineWeil.restrictScalars R K ⋙ pointFunctor ρ τ) →
      splitRank G = ↑(Module.finrank ℤ (Langlands.Representation.normLattice τ H))

end Langlands.GroupScheme.FixedWeil
