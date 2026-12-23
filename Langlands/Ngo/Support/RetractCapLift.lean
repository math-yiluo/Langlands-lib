import Langlands.Ngo.Support.SupportOrthogonality
import Langlands.Ngo.Support.SupportCapRows

/-! # Local cap lifts on a geometric summand -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj DirectSum
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- On the full complex each generator is realized by a degree minus one
map after pointed base change. On general local bases require the two
perverse pullback properties used for orthogonality. -/
def AmbientCapLift (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (A : Db ℓ X) (x : X)
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)] : Prop :=
  ∀ v : V, ∃ (Y : Scheme.{u}) (_ : TopologicalSpace.NoetherianSpace Y)
    (g : Y ⟶ X) (y : Y) (_ : g y = x)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    (f : (pull ℓ g).obj A ⟶ ((pull ℓ g).obj A) ⟦(-1 : ℤ)⟧),
    (IsOpenImmersion g ∨ ∃ hg : PreservesHeart ℓ g, PreservesSimpleBoundary ℓ g hg) ∧
    ∀ (m : ℤ) (z : stalkSpace ℓ A x m),
      ExteriorAlgebra.ι (PadicAlgCl ℓ) v • DirectSum.of (stalkSpace ℓ A x) m z =
        DirectSum.of (stalkSpace ℓ A x) (m - 1) (localCapMap ℓ g θ A f m z)

/-- One induced free action on the retract has local lifts compatible
with every family of exact support sums with distinct labels. -/
def RetractCapLiftStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    (A C : Db ℓ X) (r : Retract C A) (x : X)
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V],
    let E := ExteriorAlgebra (PadicAlgCl ℓ) V
    let H := stalkTotal ℓ C x
    let s := stalkTotalMap ℓ x r.i
    let q := stalkTotalMap ℓ x r.r
    ∀ [Module E (stalkTotal ℓ A x)], AmbientCapLift ℓ A x V → FreeInducedAction V s q →
      Module.Finite (PadicAlgCl ℓ) H ∧ ∃ _ : Module E H,
        IsScalarTower (PadicAlgCl ℓ) E H ∧ Module.Free E H ∧
        (∀ (a : E) (z : H), s (a • z) = a • s z) ∧
        (∀ (a : E) (z : stalkTotal ℓ A x), q (a • z) = a • q z) ∧
        ∀ (I : Type v) (Z : I → Set X) (P : ℤ → Heart ℓ X) (B : I → ℤ → Heart ℓ X),
          Function.Injective Z → (∀ t n, ExactSupportSum ℓ (Z t) (B t n)) →
          SupportCapLift ℓ C P B x V

end Langlands.Ngo.Support
