import Langlands.HarmonicAnalysis.AdjointInnerHaarStatement
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Unit tests under adjoint conjugacy -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

universe u v

namespace Langlands.Stabilization.Geometric

/-- Integrals in quotient coordinates. In a stable orbital integral `Index` runs through
the rational classes, `Q c` is the quotient by the centralizer, `point c` is the orbit
map and `factor c` includes the discriminant and any component factor. -/
structure OrbitalIntegrals (X : Type u) where
  Index : Type v
  Q : Index → Type v
  measurable : ∀ c, MeasurableSpace (Q c)
  volume : ∀ c, @Measure (Q c) (measurable c)
  point : ∀ c, Q c → X
  factor : Index → ℂ

namespace OrbitalIntegrals

variable {X : Type u} (R : OrbitalIntegrals.{u,v} X)

/-- Evaluation on a test in the given quotient measures. -/
def eval (f : X → ℂ) : ℂ :=
  ∑ᶠ c, R.factor c * (letI := R.measurable c
                      ∫ q, f (R.point c q) ∂R.volume c)

/-- Geometric change of variables on the row, including the quotient measures.
It is independent of the test function or choice of compact open subgroup. -/
def Transports (a : X → X) : Prop :=
  ∃ σ : Equiv.Perm R.Index, ∀ c, R.factor (σ c) = R.factor c ∧
    letI := R.measurable c
    letI := R.measurable (σ c)
    ∃ e : R.Q c ≃ᵐ R.Q (σ c), MeasurePreserving e (R.volume c) (R.volume (σ c)) ∧
      ∀ q, R.point (σ c) (e q) = a (R.point c q)

end OrbitalIntegrals

/-- The unit in fixed Haar coordinates. For the canonical measure it is `1_K`. -/
def normalizedUnit {X : Type u} [MeasurableSpace X] (dg : Measure X) (K : Set X) : X → ℂ :=
  K.indicator fun _ => ((dg K).toReal : ℂ)⁻¹

/-- Unit comparison for MW VI.1.1 and VI.5.2(1), in the untwisted case.
The conclusion applies to open subgroups in general, in particular to the
hyperspecial subgroups at a place outside the ramified set. -/
def HyperspecialUnitStatement : Prop :=
  HarmonicAnalysis.AdjointInnerHaarStatement.{u} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G Gad : GroupScheme (Spec (CommRingCat.of F))) (p : G ⟶ Gad) (hp : IsAdjointQuotient p),
    haveI := hp.isConnectedReductive.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∀ [MeasurableSpace (rationalPoints G)] [BorelSpace (rationalPoints G)]
      (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
      (K K' : Subgroup (rationalPoints G)) (m : rationalPoints Gad),
      IsOpen (K' : Set (rationalPoints G)) →
      hp.innerAction.act m '' (K : Set (rationalPoints G)) = (K' : Set (rationalPoints G)) →
      dg K' = dg K ∧
      (∀ x, normalizedUnit dg K' (hp.innerAction.act m x) = normalizedUnit dg K x) ∧
      ∀ R : OrbitalIntegrals.{u,v} (rationalPoints G), R.Transports (hp.innerAction.act m) →
        R.eval (normalizedUnit dg K') = R.eval (normalizedUnit dg K)

end Langlands.Stabilization.Geometric
