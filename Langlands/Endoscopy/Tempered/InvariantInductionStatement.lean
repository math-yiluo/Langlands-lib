import Langlands.Endoscopy.Tempered.ConnectedRemovalStatement
import Langlands.Endoscopy.Tempered.CliffordRestrictionStatement
import Langlands.Endoscopy.GenericIntertwining.Models

/-! # An invariant test for the normalized connected inductions -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker Induction
open Langlands.Endoscopy.Generic GenericIntertwining

universe g j v x i

/-- Detect the operator factor on the invariant test space of a pinned involution.
The generic eigenvalue need only be nonzero. -/
def InvariantInductionStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (P : Parabolic G) (w : Lift P P) (U : Subgroup G) (χ : U →* ℂˣ)
    (Uₘ : Subgroup P.M) (χₘ : Uₘ →* ℂˣ)
    {J : Type j} [Fintype J] (ρ : CharacterFamily.{g,j,v} P.M J),
    IsClosed (P.P : Set G) → IsClosed (U : Set G) →
    (∃ C : Set G, IsCompact C ∧ ∀ x : G, ∃ p : P.P, ∃ y ∈ C, (p : G) * y = x) →
    Jacquet.Localization.IsLimitOfCompactSubgroups U → IsOpen (χ.ker : Set U) →
    HeredityGeometry P.P U P.split.projection P.half χ Uₘ χₘ →
    (∀ b, IsSmooth ((ρ.rep b).comp P.split.projection)) →
    (∀ b, Nontrivial (functionals Uₘ χₘ (ρ.rep b)) →
      Module.finrank ℂ (functionals Uₘ χₘ (ρ.rep b)) = 1) →
    (∃! b, Nontrivial (functionals Uₘ χₘ (ρ.rep b))) →
    (∀ b, Nontrivial (functionals Uₘ χₘ (ρ.rep b)) →
      Nonempty ((w.act (ρ.rep b)).Equiv (ρ.rep b))) →
    let I := FixedClass ρ w.levi.toMulEquiv
    let π := fun b : I => ρ.rep b.val
    let Y := fixedInduction P.P P.split.projection P.half ρ w.levi.toMulEquiv
    ∀ (hY : ∀ b, IsAdmissible (Y b))
      (R : ∀ b, (P.ind (π b)).IntertwiningMap (P.ind (w.act (π b))))
      (A : ∀ b, (w.act (π b)).Equiv (π b))
      (Δ : ∀ b, Splitting.{g,max g v,x,i} (Y b)),
      (∀ b, Nontrivial (functionals Uₘ χₘ (π b)) → Function.Surjective (R b)) →
      let T := fun b => w.selfMap (π b) (R b) (A b)
      let op := operatorSum μ Y hY T
      ∀ (c : G ≃ₜ* G) (d : U ≃* U), Function.Involutive c → MeasurePreserving c μ μ →
      (∀ u : U, c u = (d u : G)) → (∀ u : U, χ (d u) = χ u) →
      ∃ f : SchwartzBruhat G, (∀ x, f (c x) = f x) ∧ outerAverage c f = f ∧ op f ≠ 0 ∧
        (∀ a, theta μ Δ a f = if Generic Δ U χ a then 1 else 0) ∧
        ∀ b : I, ∀ Ω : functionals U χ (Y b),
          Ω.val.comp (T b).toLinearMap = op f • Ω.val

end Langlands.Endoscopy.Tempered
