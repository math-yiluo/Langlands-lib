import Langlands.BruhatTits.RationalPoints.BoundedSetOperations
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Rational.MatrixEntryBoundedness
import Langlands.Representation.Plancherel.RationalCharacterValuation

/-! # Boundedness from bounded adjoint matrix entries in the norm kernel -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.BruhatTits.RationalPoints

/-- For a connected reductive group over a nonarchimedean local field, a
subgroup of the common kernel of all rational-character norms is
algebraically bounded as soon as the entries of its adjoint matrices, in
some finite coordinates of the Lie algebra, are bounded. -/
def AdjointEntryBoundednessStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    haveI : IsAffineHom G.X.hom := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    ∀ (d : ℕ) (c : Lie.FiniteCoordinates G d) (S : Subgroup (rationalPoints G)),
      S ≤ Langlands.Plancherel.rationalCommonNormKernel G →
      (Lie.adjointRepresentation c).HasBoundedRationalEntries
        (S : Set (rationalPoints G)) →
      IsAlgebraicallyBounded F G.X (S : Set (rationalPoints G))

end Langlands.BruhatTits.RationalPoints
