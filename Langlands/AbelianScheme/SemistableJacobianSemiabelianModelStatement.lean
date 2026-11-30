import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.GroupSchemeSemiabelianReduction
import Langlands.AbelianScheme.SemistableCurve
import Langlands.AlgebraicGeometry.Picard.ValuationBaseNormality

/-! # Semiabelian group models of Jacobians of curves with semistable models -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The Jacobian of a curve with a normal semistable model has a semiabelian group model
(Bosch, Lütkebohmert and Raynaud, *Néron models*, §9.4, Theorem 1, with §9.2, Example 8: the
identity component `Pic⁰_{X/V}` of the relative Picard functor). Let `V` be a discrete
valuation ring with fraction field `K`, let `x : X ⟶ Spec V` be a semistable curve with `X`
normal, and let `c : C ⟶ Spec K` be its generic fibre, through a pullback square formed by
`i : C ⟶ X`, `c`, `x` and `Spec K ⟶ Spec V`. Assume that `C` is a smooth proper
geometrically connected curve over `K` and that `(J, F)` has the Albanese property of `C`.
Then there is a smooth, separated, quasi-compact commutative group scheme `G` over `V` whose
generic fibre is isomorphic to `J` as a commutative group scheme and whose geometric special
identity component is an extension of an abelian variety by a split torus. -/
def SemistableJacobianSemiabelianModelStatement : Prop :=
  ∀ (V K : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    (X : Scheme.{u}) (x : X ⟶ Spec (.of V)) (C : Scheme.{u}) (c : C ⟶ Spec (.of K))
    (i : C ⟶ X) (J : AbelianScheme (Spec (.of K))) (F : pullback c c ⟶ J.X.left),
    IsSemistableCurve x → Langlands.AlgebraicGeometry.HasNormalStalks X →
      IsPullback i c x (Spec.algebraMap V K) → IsSmoothProperCurve c → IsAlbanese c J F →
        ∃ G : CommGroupScheme (Spec (.of V)),
          Smooth G.X.hom ∧ IsSeparated G.X.hom ∧ QuasiCompact G.X.hom ∧
            Nonempty (J.toCommGroupScheme ≅
              (CommGroupScheme.baseChange
                (NeronModelInfra.specGenericFibreInclusion V K)).obj G) ∧
            G.HasGeometricSemiabelianReduction

end Langlands.AbelianScheme
