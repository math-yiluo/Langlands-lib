import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.SemistableCurve
import Langlands.AlgebraicGeometry.Picard.ValuationBaseNormality
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # The semistable reduction theorem for curves -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The semistable reduction theorem for curves (Bosch, Lütkebohmert and Raynaud,
*Néron models*, §9.2, Theorem 7, after Artin and Winters), localized at the points over the
closed point. Let `W` be a discrete valuation ring with fraction field `L` and let `C` be a
smooth proper geometrically connected curve over `L`. Then there is a finite separable
extension `L'` of `L` such that, for every discrete valuation ring `W'` with fraction field
`L'` and a local homomorphism `W → W'` compatible with `W → L → L'`, the base change
`C_{L'}` is the generic fibre of a normal semistable curve `X` over `W'`: the square formed
by `i : C_{L'} ⟶ X`, `C_{L'} ⟶ Spec L'`, `X ⟶ Spec W'` and `Spec L' ⟶ Spec W'` is a
pullback. -/
def CurveSemistableReductionStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (C : Scheme.{u}) (c : C ⟶ Spec (.of L)),
    IsSmoothProperCurve c →
      ∃ (L' : Type u) (_ : Field L') (_ : Algebra L L'),
        Module.Finite L L' ∧ Algebra.IsSeparable L L' ∧
        ∀ (W' : Type u) [CommRing W'] [IsDomain W'] [IsDiscreteValuationRing W']
          [Algebra W W'] [IsLocalHom (algebraMap W W')] [Algebra W' L'] [IsFractionRing W' L']
          [Algebra W L'] [IsScalarTower W W' L'] [IsScalarTower W L L'],
          ∃ (X : Scheme.{u}) (x : X ⟶ Spec (.of W'))
            (i : pullback c (Spec.algebraMap L L') ⟶ X),
            IsSemistableCurve x ∧ Langlands.AlgebraicGeometry.HasNormalStalks X ∧
              IsPullback i (pullback.snd c (Spec.algebraMap L L')) x (Spec.algebraMap W' L')

end Langlands.AbelianScheme
