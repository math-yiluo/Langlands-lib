import Langlands.Stabilization.Conventions.ExceptionalPlaces
import Langlands.Global.AdelicLocalInclusion
import Langlands.Global.AdelicRestrictedProductTest

/-! # Spherical and unit factors outside the test places -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open Global Global.AdelicGroupPoints

universe u

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  (K : ∀ i : Place k, Subgroup (PlaceGroupPoints k G i))
  (f : AdelicGroupPoints k G → ℂ)

/-- Unramified Hecke condition in one finite variable. -/
def sphericalAt (v : FinitePlace k) : Prop :=
  ∀ a ∈ K (.inr v), ofPlace k G (.inr v) a ∈ biStabilizer f

/-- The support condition in one finite variable. -/
def supportedAtLevel (v : FinitePlace k) : Prop :=
  ∀ x, f x ≠ 0 → atPlace k G (.inr v) x ∈ K (.inr v)

/-- In the ordinary case the section in the variable at `v` is its value at
one times the characteristic function of `K v`. -/
def unitAt (v : FinitePlace k) : Prop :=
  ∀ x y : AdelicGroupPoints k G, atPlace k G (.inr v) y = 1 →
    (∀ i : Place k, i ≠ .inr v → atPlace k G i x = atPlace k G i y) →
    f x = (K (.inr v) : Set (PlaceGroupPoints k G (.inr v))).indicator (fun _ => f y) (atPlace k G (.inr v) x)

/-- Arthur's finite sets outside which the test is spherical. -/
def arthurTestSets : Set (Set (Place k)) := allowed (exceptional (sphericalAt K f))

/-- Off `V` impose the ordinary unit condition on functions, with `R` the
prescribed set of ramified places. -/
def mwUnitSets (R : Set (Place k)) : Set (Set (Place k)) :=
  allowed (R ∪ exceptional (unitAt K f))

/-- The ordinary test comparison and the least enlargement by test places. -/
def TestPlacesStatement : Prop :=
  ∀ (k : Type u) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom]
    (K : ∀ i : Place k, Subgroup (PlaceGroupPoints k G i))
    (f : AdelicGroupPoints k G → ℂ),
    (∀ v, unitAt K f v ↔ sphericalAt K f v ∧ supportedAtLevel K f v) ∧
    (∀ R V, V ∈ mwUnitSets K f R ↔ V ∈ arthurTestSets K f ∧ R ⊆ V ∧
      ∀ v : FinitePlace k, Sum.inr v ∉ V → supportedAtLevel K f v) ∧
    (IsUniformlyIntegral k G K →
      (∃ L : Subgroup (FiniteAdelicGroupPoints k G), IsOpen (L : Set (FiniteAdelicGroupPoints k G)) ∧
        ∀ a ∈ L, ofFinite k G a ∈ biStabilizer f) →
      IsLeast (arthurTestSets K f) (exceptional (sphericalAt K f))) ∧
    (IsUniformlyIntegral k G K →
      (∀ x : AdelicGroupPoints k G, ∀ᶠ v : FinitePlace k in cofinite,
        atPlace k G (.inr v) x ∈ K (.inr v)) →
      (∀ v : FinitePlace k, IsOpen (K (.inr v) : Set (PlaceGroupPoints k G (.inr v)))) →
      IsAdelicTestFunction k G f → ∀ R : Set (Place k), R.Finite →
        IsLeast (mwUnitSets K f R) (R ∪ exceptional (unitAt K f)))

end Langlands.Stabilization.Conventions
