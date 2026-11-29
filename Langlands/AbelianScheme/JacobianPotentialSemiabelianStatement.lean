import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Mathlib.FieldTheory.Separable

/-! # Potential semiabelian reduction of Jacobians -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The Jacobian of a curve over the fraction field of a discrete valuation ring has
potentially semiabelian reduction (Bosch, Lütkebohmert and Raynaud, *Néron models*, §7.4,
discussion after Theorem 1, from the semistable reduction theorem for curves, §9.2,
Theorem 7). Let `W` be a discrete valuation ring with fraction field `L`, let `C` be a smooth
proper geometrically connected curve over `L` and let `(J, F)` have the Albanese property of
`C`, so that `J` is the Jacobian of `C`. Then there is a finite separable extension `L'` of
`L` such that, for every discrete valuation ring `W'` with fraction field `L'` and a local
homomorphism `W → W'` compatible with `W → L → L'`, the base change of `J` to `L'` has a
Néron model over `W'` whose geometric special identity component is an extension of an
abelian variety by a split torus. -/
def JacobianPotentialSemiabelianStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (C : Scheme.{u}) (c : C ⟶ Spec (.of L)) (J : AbelianScheme (Spec (.of L)))
    (F : pullback c c ⟶ J.X.left),
    IsSmoothProperCurve c → IsAlbanese c J F →
      ∃ (L' : Type u) (_ : Field L') (_ : Algebra L L'),
        Module.Finite L L' ∧ Algebra.IsSeparable L L' ∧
        ∀ (W' : Type u) [CommRing W'] [IsDomain W'] [IsDiscreteValuationRing W']
          [Algebra W W'] [IsLocalHom (algebraMap W W')] [Algebra W' L'] [IsFractionRing W' L']
          [Algebra W L'] [IsScalarTower W W' L'] [IsScalarTower W L L'],
          ∃ N : NeronModel W' L' ((baseChange (Spec.algebraMap L L')).obj J),
            N.HasGeometricSemiabelianReduction

end Langlands.AbelianScheme
