import Langlands.Ngo.Support.CapStalkComparison
import Langlands.Ngo.Support.CapPullback
import Langlands.Ngo.Nonstandard.CapProduct

/-! # Equivariant cap lifts from a geometric product calculation -/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum TensorProduct
open Langlands.Geometry.Perverse Langlands.Ngo.Nonstandard

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

/-- The total graded space at a geometric point in ordinary cohomological degrees. -/
abbrev pointTotal (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K ≠ ℓ)]
    (B : Db ℓ (point K).left) :=
  ⨁ m : ℤ, ((pointDbGrade ℓ K m).obj B : Type (u+1))

/-- A geometric fibre which is a projector summand of a product. For each
exterior generator one local class realizes the prescribed operation in
all degrees after restriction to the geometric point. -/
def GeometricCapProduct (ℓ : ℕ) [Fact ℓ.Prime] {Y : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace Y] {K : Type u} [Field K] [Fact (ringChar K ≠ ℓ)]
    (h : (point K).left ⟶ Y) {H A : Db ℓ Y} (c : H ⊗ A ⟶ A)
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V] : Prop :=
  let F := PadicAlgCl ℓ
  let R := ExteriorAlgebra F V
  let B := (pull ℓ h).obj A
  let G := fun m => ((pointDbGrade ℓ K m).obj B : Type (u+1))
  ∃ (P E : Type (u+1)) (_ : AddCommGroup P) (_ : Module F P) (_ : Module R P)
    (_ : IsScalarTower F R P) (_ : Module.Finite F P) (_ : Module.Free R P)
    (_ : AddCommGroup E) (_ : Module F E) (_ : Module.Finite F E)
    (s : pointTotal ℓ K B →ₗ[F] P ⊗[F] E) (p : P ⊗[F] E →ₗ[F] pointTotal ℓ K B),
    Function.LeftInverse p s ∧ CommutesWithGenerators V (s.comp p) ∧
    ∀ v : V, ∃ a : (𝟙_ (Db ℓ Y)) ⟦(1 : ℤ)⟧ ⟶ H,
      let f := capGenerator ℓ (pullCapAction ℓ h c) (pullCapClass ℓ h a)
      ∀ (m : ℤ) (z : G m), s (DirectSum.of G (m - 1) (pointCapMap ℓ K f m z)) =
        ExteriorAlgebra.ι F v • s (DirectSum.of G m z)

/-- Transport the geometric product and local generator calculations to
the original stalk, preserving every symmetry of the ambient action. -/
def GeometricCapsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X Y : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Y] (x : X) (y : Y) (g : Y ⟶ X), g y = x →
    (fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y) →
    (IsOpenImmersion g ∨ ∃ hg : PreservesHeart ℓ g, PreservesSimpleBoundary ℓ g hg) →
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [Fact (ringChar K ≠ ℓ)] (h : (point K).left ⟶ Y),
    (fiber ℓ Y y ≅ upperStar (Profinite.padicAlgClRingObj ℓ) h ⋙ fieldFiber K ℓ) →
    ∀ (H A : Db ℓ X) (c : H ⊗ A ⟶ A) (Γ : Type v) (φ : Γ → End A),
    (∀ t, c ≫ (φ t).asHom = H ◁ (φ t).asHom ≫ c) →
    ∀ (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [Module.Finite (PadicAlgCl ℓ) V],
    GeometricCapProduct ℓ h (pullCapAction ℓ g c) V →
    let R := ExteriorAlgebra (PadicAlgCl ℓ) V
    let T := stalkTotal ℓ A x
    Module.Finite (PadicAlgCl ℓ) T ∧ ∃ _ : Module R T, IsScalarTower (PadicAlgCl ℓ) R T ∧
      Module.Free R T ∧ IsCapProduct ℓ A x V ∧ HasEquivariantCaps ℓ φ x V

end Langlands.Ngo.Support
