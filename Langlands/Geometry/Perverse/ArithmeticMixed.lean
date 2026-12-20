import Langlands.Geometry.Perverse.MixedDual
import Langlands.Geometry.Perverse.ArithmeticWeights

/-! # Mixed arithmetic complexes and direct images -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Langlands.Henniart.Laumon
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Mixedness of an arithmetic complex via its canonical Weil realization. -/
def ArithmeticMixed {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] :
    ObjectProperty (Db ℓ X.left) :=
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  (WeilMixed ι).inverseImage (weilRealization k ℓ X)

/-- The mixed subcategory is thick. Pullback and both direct images preserve
mixedness, with a functorial comparison for ordinary direct image. -/
def ArithmeticMixedStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    (ArithmeticMixed ι X).IsTriangulated ∧ (ArithmeticMixed ι X).IsStableUnderRetracts ∧
    ∀ (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
      (f : X ⟶ Y) [LocallyOfFiniteType f.left] [QuasiCompact f.left] [IsSeparated f.left],
      letI : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
      letI : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
      letI : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
      ∃ h : PushStable ℓ f.left,
        Nonempty (push ℓ f.left h ⋙ weilRealization k ℓ Y ≅
          weilRealization k ℓ X ⋙ WeilComplex.derivedLowerStar f.left) ∧
        (∀ L : Db ℓ Y.left, ArithmeticMixed ι Y L →
          ArithmeticMixed ι X ((pull ℓ f.left).obj L)) ∧
        ∀ K : Db ℓ X.left, ArithmeticMixed ι X K →
          ArithmeticMixed ι Y ((push ℓ f.left h).obj K) ∧
          ∀ c : Compactification f.left, ArithmeticMixed ι Y
            ((boundedConstructibleLowerShriekOfCompactification ℓ c).obj K)

end Langlands.Geometry.Perverse
