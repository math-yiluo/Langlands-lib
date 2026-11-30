import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.AbelianScheme.SemistableCurve
import Langlands.AlgebraicGeometry.Picard.ValuationBaseNormality

/-! # Néron models of Jacobians of curves with normal semistable models -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The Jacobian of a curve with a normal semistable model has semiabelian Néron reduction
(Bosch, Lütkebohmert and Raynaud, *Néron models*, §9.7, Corollary 2, with §9.2, Example 8).
Let `V` be a discrete valuation ring with fraction field `K`, let `x : X ⟶ Spec V` be a
semistable curve with `X` normal, and let `c : C ⟶ Spec K` be its generic fibre, through a
pullback square formed by `i : C ⟶ X`, `c`, `x` and `Spec K ⟶ Spec V`. Assume that `C` is a
smooth proper geometrically connected curve over `K` and that `(J, F)` has the Albanese
property of `C`, so that `J` is the Jacobian of `C`. Then `J` has a Néron model over `V`
whose geometric special identity component is an extension of an abelian variety by a split
torus. -/
def SemistableJacobianNeronStatement : Prop :=
  ∀ (V K : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    (X : Scheme.{u}) (x : X ⟶ Spec (.of V)) (C : Scheme.{u}) (c : C ⟶ Spec (.of K))
    (i : C ⟶ X) (J : AbelianScheme (Spec (.of K))) (F : pullback c c ⟶ J.X.left),
    IsSemistableCurve x → Langlands.AlgebraicGeometry.HasNormalStalks X →
      IsPullback i c x (Spec.algebraMap V K) → IsSmoothProperCurve c → IsAlbanese c J F →
        ∃ N : NeronModel V K J, N.HasGeometricSemiabelianReduction

end Langlands.AbelianScheme
