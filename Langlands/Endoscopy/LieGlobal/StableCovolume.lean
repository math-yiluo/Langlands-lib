import Langlands.Endoscopy.LieGlobal.LieOrbital
import Langlands.Endoscopy.LieKernel.Comparison

/-! # Common centralizer volumes within a regular stable class -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme Weighted.RationalLie

universe u

/-- An isomorphism of stabilizers carrying the principal subgroups onto one
another transports any choice of measures at the base to a compatible choice
at the second point with the same extended rational covolume. -/
def StableCovolumeStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    (K : Type u) [Field K] [Algebra k K] [IsGalois k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {n : ℕ}, Lie.FiniteCoordinates G n →
    ∀ {X Y : Additive (lieKernel G k)}, RegularTorus X → RegularTorus Y →
    Y ∈ LieKernel.stable G K X →
    ∃ E : adelicLieStabilizer X ≃ₜ* adelicLieStabilizer Y,
      (∀ x : adelicLieStabilizer X,
        x.val ∈ principalLieStabilizer X ↔ (E x).val ∈ principalLieStabilizer Y) ∧
      ∀ M : LieOrbitalMeasures X, ∃ N : LieOrbitalMeasures Y,
        N.stabilizer = M.stabilizer.map E ∧ N.rational Set.univ = M.rational Set.univ

end Langlands.Endoscopy.LieGlobal
