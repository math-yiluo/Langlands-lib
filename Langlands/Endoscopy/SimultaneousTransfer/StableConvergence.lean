import Langlands.Endoscopy.SimultaneousTransfer.Stable

/-! # Convergence of the auxiliary orbital integrals

For an auxiliary central extension `C → J → H` with its chosen stable data, the orbit of a
regular lift `p` under the downstairs group is recorded, after projection, by the semisimple
orbit map of `π(p)` in `H(F)`. Properness of that map and integrability of continuous
functions supported over a compact set via a proper map give the absolute convergence of every
auxiliary orbital integral. This proves `StableConvergenceStatement`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

/-- A geometrically inner automorphism has geometric outer order one. -/
theorem GeometricallyInner.finiteGeometricOuterOrder {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (h : GeometricallyInner θ) :
    FiniteGeometricOuterOrder θ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨1, Nat.one_pos, t, ?_⟩
  simp only [Function.iterate_one, Iso.refl_trans]
  exact ht

namespace Auxiliary

variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} [TopologicalSpace F] [IsAffine H.X.left] [IsAffine J.X.left]

/-- The projection of the upstairs orbit is the semisimple orbit map of the projected point. -/
theorem project_orbit (E : Auxiliary θ φ) (A : E.Action) (p : Regular φ) (P : E.Projection p)
    (q : LeftQuotient (neutralPoints P.i)) :
    E.project (E.orbit A p P q) = cosetOrbit (rationalTwist θ) (E.project p.val) P.le q := by
  induction q using Quotient.inductionOn with
  | h x => exact A.projects x p.val

/-- The restriction of a test, pulled back to `H(F)`, is continuous. -/
theorem continuous_restriction (E : Auxiliary θ φ) (χ : rationalPoints E.C.toGrp →* ℂˣ)
    (A : E.Action) (p : Regular φ) (P : E.Projection p) (f : E.testSpace χ) :
    Continuous (fun x : rationalPoints H =>
      E.restriction χ A p P f (Quotient.mk _ x)) :=
  f.property.1.continuous.comp (A.continuous p.val)

/-- A nonzero value of the restriction of a test lies over the support bound of the test. -/
theorem restriction_support (E : Auxiliary θ φ) (χ : rationalPoints E.C.toGrp →* ℂˣ)
    (A : E.Action) (p : Regular φ) (P : E.Projection p) (f : E.testSpace χ) :
    ∃ K : Set (rationalPoints H), IsCompact K ∧
      ∀ q, E.restriction χ A p P f q ≠ 0 →
        cosetOrbit (rationalTwist θ) (E.project p.val) P.le q ∈ K := by
  obtain ⟨-, -, K, hK, hsupp⟩ := f.property
  exact ⟨K, hK, fun q hq => E.project_orbit A p P q ▸ hsupp _ hq⟩

end Auxiliary

/-- Convergence of the auxiliary orbital integrals from properness of the projected semisimple
orbit and integrability over a proper orbit map. -/
theorem stableConvergence : StableConvergenceStatement.{u} := by
  intro proper integrable F _ _ _ _ _ H J _ _ _ _ _ θ φ E S p f
  have hproper : IsProperMap
      (cosetOrbit (rationalTwist θ) (E.project p.val) (S.projection p).le) :=
    proper H E.downstairs.isConnectedReductive θ E.innerDown.finiteGeometricOuterOrder
      (E.project p.val) (S.projection p).toSemisimpleModel (S.projection p).le
  exact integrable (neutralPoints (S.projection p).i) S.dg (S.measures p) _ hproper _
    (E.continuous_restriction S.χ S.action p (S.projection p) f)
    (E.restriction_support S.χ S.action p (S.projection p) f)

end Langlands.Endoscopy.SimultaneousTransfer
