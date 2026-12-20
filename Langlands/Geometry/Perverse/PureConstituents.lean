import Langlands.Geometry.Perverse.FilteredWeightBounds

/-! # Weight filtrations and geometric splitting from pure simple constituents -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Each simple quotient of a subobject of `K` satisfies `P`. -/
def OnSimpleSubquotients {C : Type*} [Category* C] [HasZeroMorphisms C]
    (P : C → Prop) (K : C) : Prop :=
  ∀ (A S : C) (i : A ⟶ K) (p : A ⟶ S), Mono i → Epi p → Simple S → P S

/-- Each simple constituent is arithmetically pure of some weight. -/
def PureConstituents {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (K : Heart ℓ X.left) : Prop :=
  OnSimpleSubquotients (fun S ↦ ∃ v : ℝ, ArithmeticPure ι v X S.obj) K

/-- Pure constituents give arithmetic weight filtrations. If the constituents
of all perverse cohomology objects are pure, purity of the complex implies
purity in the expected weights and a splitting over the algebraic closure. -/
def PureConstituentsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
    let Y := geometricFiberOver X
    let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
    let h' := hasMiddleCut (AlgebraicClosure k)
      (.inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩) ℓ Fact.out Y.left Y.hom 0
    ∀ ι : PadicAlgCl ℓ →+* ℂ,
      (∀ A : Heart ℓ X.left, PureConstituents ι X A → ArithmeticWeightFiltration ι X 0 A.obj) ∧
      ∀ K : Db ℓ X.left,
        (∀ i : ℤ, PureConstituents ι X ((perverseCohomology ℓ X.left h i).obj K)) →
        FilteredPerverseCohomology ι X K ∧ ∀ w : ℝ, ArithmeticPure ι w X K →
          let L : Db ℓ Y.left := (pull ℓ X.hom.geometricFiberProj).obj K
          GradedPure ι w X K ∧ VanishingSteps ℓ Y.left h' L ∧
          ∀ a b : ℤ, ge ℓ X.left a K → le ℓ X.left b K →
            Nonempty (L ≅ ⨁ fun j : Set.Icc a b ↦ piece ℓ Y.left h' L j.val)

end Langlands.Geometry.Perverse
