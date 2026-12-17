import Langlands.Geometry.Perverse.WeilWeights
import Langlands.Geometry.Perverse.SeparatedDirectImage
import Langlands.Correspondence.Laumon.FourierRealization

/-! # Weights on arithmetic bounded constructible complexes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Purity of an arithmetic object tested by its geometric fibre with Weil action. -/
def ArithmeticPure {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (K : Db ℓ X.left) : Prop :=
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  WeilPure ι w ((weilRealization k ℓ X).obj K)

/-- The proper arithmetic direct image and the Weil direct image agree
under realization. Purity passes to proper direct images and shifts. -/
def ArithmeticWeightsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    (∀ (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (K : Db ℓ X.left) (n : ℤ),
      ArithmeticPure ι (w + n) X (K⟦n⟧) ↔ ArithmeticPure ι w X K) ∧
    ∀ (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
      (f : X ⟶ Y) [IsProper f.left],
      letI : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
      letI : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
      letI : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
      ∃ h : PushStable ℓ f.left,
        Nonempty (push ℓ f.left h ⋙ weilRealization k ℓ Y ≅
          weilRealization k ℓ X ⋙ WeilComplex.derivedLowerStar f.left) ∧
        ∀ (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (K : Db ℓ X.left),
          ArithmeticPure ι w X K → ArithmeticPure ι w Y ((push ℓ f.left h).obj K)

end Langlands.Geometry.Perverse
