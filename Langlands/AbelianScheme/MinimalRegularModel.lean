import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import WeilConjectures.AlgebraicGeometry.Regular

/-! # Regular proper models and minimal regular models of curves over a base ring -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- A regular proper model over `R` of a scheme `c : C ⟶ Spec K`, where `K` is an `R`-algebra
(Stacks Project, Semistable Reduction, Section 8, tag 0C2R, for a discrete valuation ring `R`
with fraction field `K`): a proper flat morphism `x : X ⟶ Spec R` with `X` regular (every local
ring of `X` is a regular local ring), together with a morphism `i : C ⟶ X` identifying `C`
with the generic fibre: the square formed by `i`, `c`, `x` and `Spec K ⟶ Spec R` is a
pullback. -/
def IsRegularProperModel {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X) : Prop :=
  AlgebraicGeometry.IsRegular X ∧ IsProper x ∧ Flat x ∧ IsPullback i c x (Spec.algebraMap R K)

/-- A minimal regular model over `R` of `c : C ⟶ Spec K`, in the sense of relative minimality:
a regular proper model `(X, x, i)` such that every morphism of models from it to a regular
proper model `(Y, y, j)`, that is every `f : X ⟶ Y` with `f ≫ y = x` and `i ≫ f = j`, is an
isomorphism. For a smooth projective curve `C` over the fraction field `K` of a discrete
valuation ring `R` with `H⁰(C, 𝒪_C) = K`, these are the minimal models of the Stacks Project
(Semistable Reduction, Definition 8.4, tag 0C2V: regular proper models without exceptional
curves of the first kind); the paired Markdown explains the comparison. -/
def IsMinimalRegularModel {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X) : Prop :=
  IsRegularProperModel c x i ∧
    ∀ (Y : Scheme.{u}) (y : Y ⟶ Spec (.of R)) (j : C ⟶ Y) (f : X ⟶ Y),
      IsRegularProperModel c y j → f ≫ y = x → i ≫ f = j → IsIso f

end Langlands.AbelianScheme
