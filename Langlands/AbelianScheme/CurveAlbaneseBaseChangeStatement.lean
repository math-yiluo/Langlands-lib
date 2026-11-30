import Langlands.AbelianScheme.CurveAlbanese
import Mathlib.FieldTheory.Separable

/-! # Base change of the Albanese property of a curve along a finite separable field extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The Albanese property of a smooth proper curve over a field is preserved by finite separable
extension of the base field (the Jacobian commutes with extension of the base field: Milne,
*Jacobian varieties*, Theorem 1.1, Remark 1.7, Proposition 6.4). Let `L → L'` be a finite
separable field extension,
`C` a smooth proper geometrically connected curve over `L` and `(J, F)` a pair with the
Albanese property of `C`. Write `C' = C ×_L L'` and `J' = J ×_L L'`. Then there is a morphism
`F' : C' ×_{L'} C' ⟶ J'` whose first component `C' ×_{L'} C' ⟶ J` is the canonical map
`C' ×_{L'} C' ⟶ C ×_L C` followed by `F`, and `(J', F')` has the Albanese property of `C'`. -/
def CurveAlbaneseBaseChangeStatement : Prop :=
  ∀ (L L' : Type u) [Field L] [Field L'] [Algebra L L']
    (C : Scheme.{u}) (c : C ⟶ Spec (.of L)) (J : AbelianScheme (Spec (.of L)))
    (F : pullback c c ⟶ J.X.left),
    Module.Finite L L' → Algebra.IsSeparable L L' →
    IsSmoothProperCurve c → IsAlbanese c J F →
      ∃ F' : pullback (pullback.snd c (Spec.algebraMap L L'))
          (pullback.snd c (Spec.algebraMap L L')) ⟶
          ((baseChange (Spec.algebraMap L L')).obj J).X.left,
        F' ≫ pullback.fst J.X.hom (Spec.algebraMap L L') =
            pullback.map (pullback.snd c (Spec.algebraMap L L'))
              (pullback.snd c (Spec.algebraMap L L')) c c
              (pullback.fst c (Spec.algebraMap L L')) (pullback.fst c (Spec.algebraMap L L'))
              (Spec.algebraMap L L') pullback.condition.symm pullback.condition.symm ≫ F ∧
          IsAlbanese (pullback.snd c (Spec.algebraMap L L'))
            ((baseChange (Spec.algebraMap L L')).obj J) F'

end Langlands.AbelianScheme
