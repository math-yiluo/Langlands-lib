import Langlands.Endoscopy.Tempered.ConnectedRemovalStatement
import Langlands.Endoscopy.GenericIntertwining.Models
import Langlands.Endoscopy.Tempered.LeviIsolationStatement
import Langlands.Endoscopy.Tempered.RestrictedComparisonStatement

/-! # Weak proportionality for the Weyl-fixed normalized inductions -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker Induction
open Langlands.Endoscopy.Generic GenericIntertwining

universe g h j i a v x w c s u k b z r y d l

/-- Distributions on the connected tests with a separate ambient index on each side. -/
def indexedPair {G : Type g} [TopologicalSpace G] {H : Type h} [TopologicalSpace H]
    (matchTest : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (op : Distribution G) (stable : Distribution H) (n m : ℕ) :
    LocalPair.{g,h} (SchwartzBruhat G) where
  target := SchwartzBruhat H
  matchesTest := matchTest
  op f := (n : ℂ)⁻¹ * op f
  stable g := (m : ℂ)⁻¹ * stable g

/-- A realization of the common archimedean factors on sufficiently many tests. -/
def RestrictedComparison.RealizesLevi {X : Type c} {F : Type g}
    (D : RestrictedComparison X F) (L : LeviTests X) : Prop :=
  ∀ t, ∃ t' : D.archTests, ∀ x, D.arch x t' = L.value x t

/-- Conditional weak comparison for the actual fixed inductions. The first relation
keeps both indices. The second uses the distributions of `ConnectedRemovalStatement`. -/
def InducedWeakStatement : Prop :=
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
      (_ : ∀ b, Splitting.{g,max g v,x,i} (Y b)),
      (∀ b, Nontrivial (functionals Uₘ χₘ (π b)) → Function.Surjective (R b)) →
      let T := fun b => w.selfMap (π b) (R b) (A b)
      let op := operatorSum μ Y hY T
      ∀ {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
        [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
        [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
        {B : Type a} [Fintype B] (σ : CharacterFamily.{h,a,w} H B) (weight : B → ℂ)
        (matchTest : SchwartzBruhat G → SchwartzBruhat H → Prop) (n m : ℕ),
        n ≠ 0 → m ≠ 0 →
        let st := σ.weighted ν weight
        ∀ {X : Type c} [Fintype X]
          (D : RestrictedComparison.{c,g,h,s,u,k,b,z} X (SchwartzBruhat G)) (x₀ : X),
          D.distinguished x₀ = indexedPair matchTest op st n m →
          D.Summed → D.Factors → D.Transfers →
          (∀ v, ∃ p, (D.auxiliary v x₀).op p ≠ 0) →
          ∀ (L : LeviTests.{c,r,y,d} X) [∀ v, Nonempty (L.Y v)]
            {Λ : Type l} [Monoid Λ] (coord : X → (Λ →* ℂ)),
            Function.Injective coord → L.Covers coord →
            (∀ v, LinearIndependent ℂ (L.trace v)) → D.RealizesLevi L →
            ∃ e : ℂ, e ≠ 0 ∧
              Proportional matchTest ((n : ℂ)⁻¹ • op) ((m : ℂ)⁻¹ • st) e ∧
              Proportional matchTest op st ((m : ℂ) * e * (n : ℂ)⁻¹)

end Langlands.Endoscopy.Tempered
