import Langlands.Geometry.Perverse.ArithmeticWeights
import Langlands.Geometry.Perverse.ImmersionSupport

/-! # Arithmetic weight bounds and vanishing on the geometric fibre -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Langlands.Henniart.Laumon
open AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- An upper weight bound on the Weil realization. -/
def ArithmeticWeightLE {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (K : Db ℓ X.left) : Prop :=
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  ((weilRealization k ℓ X).obj K).IsMixedOfWeightsAtMost ι w

/-- A lower weight bound on the Weil realization, tested on its Verdier dual. -/
def ArithmeticWeightGE {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (K : Db ℓ X.left) : Prop :=
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  WeilWeightGE ι w ((weilRealization k ℓ X).obj K)

/-- Geometric pullback is the underlying complex of Weil realization, compatibly
with morphisms. A strict weight gap forces geometric vanishing in the given degree. -/
def ArithmeticVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    let R := weilRealization k ℓ X
    let P := pull ℓ X.hom.geometricFiberProj
    Nonempty (R ⋙ WeilComplex.forget ⋙
        (adicSheafDerivedEquivCondensedMod ℓ X.hom.geometricFiber).functor ≅
      P ⋙ (boundedConstructible _).ι) ∧
    (∀ (K M : Db ℓ X.left) (f : K ⟶ M),
      P.map f = 0 ↔ WeilComplex.forget.map (R.map f) = 0) ∧
    ∀ (ι : PadicAlgCl ℓ →+* ℂ) (v w : ℝ) (K M : Db ℓ X.left) (i : ℤ),
      ArithmeticWeightLE ι v X K → ArithmeticWeightGE ι w X M → v < w + i →
        ∀ f : K ⟶ M⟦i⟧, P.map f = 0

end Langlands.Geometry.Perverse
