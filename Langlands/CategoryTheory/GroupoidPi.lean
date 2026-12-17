import Langlands.CategoryTheory.GroupoidCardinality
import Mathlib.CategoryTheory.Pi.Basic
import WeilConjectures.Mathlib.CategoryTheory.Endofunctor.Algebra

/-! # Weighted cardinalities and fixed objects in dependent products -/

open CategoryTheory CategoryTheory.Endofunctor

namespace Langlands.GroupoidCardinality

universe t u v w

variable {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- Pointwise product of a finite family of weights. -/
def Weight.pi [Fintype I] {K : Type w} [CommMonoid K] (a : ∀ i, Weight (C i) K) :
    Weight (∀ i, C i) K where
  val x := ∏ i, (a i).val (x i)
  invariant f := Finset.prod_congr rfl fun i _ => (a i).invariant (f i)

/-- Read the fixed structure on each coordinate. -/
noncomputable def fixedPi (F : ∀ i, C i ⥤ C i) :
    IsoAlgebra (Functor.pi F) ⥤ ∀ i, IsoAlgebra (F i) :=
  Functor.pi' fun i => IsoAlgebra.mapOfNatIso
    (show CategoryTheory.Pi.eval C i ⋙ F i ≅ Functor.pi F ⋙ CategoryTheory.Pi.eval C i from
      Iso.refl _)

/-- A finite dependent product has the product mass, also for empty
index type. Fixed objects for coordinatewise functors split into factors. -/
def PiStatement : Prop :=
  ∀ (I : Type t) [Fintype I] (C : I → Type u) [∀ i, Category.{v} (C i)],
    (∀ h : ∀ i, IsFinite (C i), ∃ H : IsFinite (∀ i, C i),
      ∀ (K : Type w) [Field K] (a : ∀ i, Weight (C i) K),
        weightedCard H (Weight.pi a) = ∏ i, weightedCard (h i) (a i)) ∧
    ∀ F : ∀ i, C i ⥤ C i, (fixedPi F).IsEquivalence

end Langlands.GroupoidCardinality
