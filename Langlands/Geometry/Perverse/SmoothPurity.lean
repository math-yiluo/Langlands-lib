import Langlands.Geometry.Perverse.ArithmeticWeights
import WeilConjectures.WeilSheaf.Stalk

/-! # Pure coefficients on smooth schemes and proper direct image -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Punctual purity of a lisse Weil sheaf on a smooth scheme of pure
dimension gives purity in the duality sense. For arithmetic complexes
the constant sheaf and its proper direct images have weight zero. -/
def SmoothPurityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom],
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    (∀ (P : WeilSheaf k ℓ X.left) (w : ℝ), P.IsLisse → P.IsPunctuallyPureOfWeight ι w →
      WeilPure ι w (WeilSheaf.toComplex.obj P)) ∧
    ArithmeticPure ι 0 X (𝟙_ (Db ℓ X.left)) ∧
    ∀ (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
      (f : X ⟶ Y) [IsProper f.left], ∃ h : PushStable ℓ f.left,
      ArithmeticPure ι 0 Y ((push ℓ f.left h).obj (𝟙_ (Db ℓ X.left)))

end Langlands.Geometry.Perverse
