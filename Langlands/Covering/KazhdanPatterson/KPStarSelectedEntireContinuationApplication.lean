import Langlands.Covering.KazhdanPatterson.KPStarSelectedEntireContinuation

/-! # Entire regularization under the adelic application hypotheses -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open Filter _root_.MeasureTheory NumberField KTheory
open Langlands.GeneralLinear Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

set_option hygiene false in
local notation "D₀" =>
  kpNumberFieldAdelicCocycleData (K := K) (n := n) (r := m + 1) hζ c hc ρ (J := J) hJ s hs

/-- The selected-place continuation criterion for an additive adelic Haar measure
of covolume one and a faithful coefficient character. -/
def KPStarSelectedEntireContinuationApplicationStatement : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
    (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
    (hc : ∀ q : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
        Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
    (ρ : ∀ q : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
    {J : ∀ q : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
    (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
      J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
    (s : ∀ q : KTheory.NumberFieldPlace K, J q →*
      (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
    (hs : ∀ q (x : J q), (s q x).right = x.val)
    (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
      (a b : (placeCompletion K q)ˣ),
      ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (m + 1) K))
    [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
    [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
    (hOpen : ∀ᶠ q in cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
    (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
    (ε : rootsOfUnity n K →* ℂˣ) (μA : @Measure (Adeles K) (borel (Adeles K))),
    IsCovolumeOneAdeleHaar μA → Function.Injective ε →
      KPStarSelectedEntireContinuationStatement.{u} hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μA

end Langlands.KazhdanPatterson.WeilHilbertSymbol
