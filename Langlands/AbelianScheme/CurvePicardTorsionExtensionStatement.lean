import Langlands.AbelianScheme.CurveAlbanese
import Mathlib.FieldTheory.Separable
import WeilConjectures.AlgebraicGeometry.Curve
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! # Rational points and full torsion of the Picard group after a finite separable extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Rational points and `n`-torsion of the Picard group of a curve over a finite separable
extension (Stacks Project, Algebraic Curves, Lemma 17.2, tag 0CDU, extended to genus zero).
Let `C` be a smooth proper geometrically connected curve of genus `g` over a field `K` and let
`n` be a natural number which is nonzero in `K`. Then there is a finite separable extension
`K'` of `K` such that `C_{K'} = C ×_K K'` has a `K'`-rational point (a section of
`C_{K'} ⟶ Spec K'`) and the Picard group of `C_{K'}` contains a subgroup isomorphic to
`(ℤ/nℤ)^{2g}`: there is an injective group homomorphism from `(ℤ/nℤ)^{2g}` to `Pic(C_{K'})`.
The genus is `AlgebraicGeometry.Scheme.Hom.genus`, the dimension of the space of global
differential forms. -/
def CurvePicardTorsionExtensionStatement : Prop :=
  ∀ (K : Type u) [Field K] (C : Scheme.{u}) (c : C ⟶ Spec (.of K)) (n : ℕ),
    IsSmoothProperCurve c → (n : K) ≠ 0 →
      ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K'),
        Module.Finite K K' ∧ Algebra.IsSeparable K K' ∧
        (∃ s : Spec (.of K') ⟶ pullback c (Spec.algebraMap K K'),
          s ≫ pullback.snd c (Spec.algebraMap K K') = 𝟙 _) ∧
        ∃ φ : Multiplicative (Fin (2 * c.genus) → ZMod n) →*
            (pullback c (Spec.algebraMap K K')).Pic,
          Function.Injective φ

end Langlands.AbelianScheme
