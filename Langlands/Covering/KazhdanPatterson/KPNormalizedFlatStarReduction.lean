import Langlands.Covering.KazhdanPatterson.KPIntertwiningStarTransfer
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatIntertwining

/-! # Reduction of normalized flat intertwining to star averages -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)

attribute [local instance] trivialCoefficientAction

universe u v

/-- A scalar standard intertwining integral admits a holomorphic value on the
normalization strip, subject to the completed-factor identity at the regular
points of the dominant chamber. -/
def HasKPNormalizedFlatIntertwiningContinuation {r : ℕ} (n : ℕ) (l : Fin r → ℝ)
    (w : Equiv.Perm (Fin r)) (Λ Λ' : Fin r → Fin r → ℂ → ℂ) (J : (Fin r → ℂ) → ℂ) : Prop :=
  ∃ h : (Fin r → ℂ) → ℂ,
    DifferentiableOn ℂ h {ν | ∀ k m : Fin r, k < m →
      (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} ∧
    ∀ ν ∈ kpEisensteinConvergenceSet l,
      (∀ p ∈ permutationInversions r w,
        AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
          AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2))) →
      (∏ p ∈ permutationInversions r w, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * J ν =
        (∏ p ∈ permutationInversions r w, Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h ν

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "π" => kpNumberFieldAdelicProjection D
local notation "S₀" => kpRationalPowerCenterSubgroup D c σ
local notation "P" => kpPowerCenterPreimage D c
local notation "T" => kpAdelicTorusPreimage D
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "AdeleMeasure" => @Measure (Adeles K) (borel (Adeles K))

/-- Each flat deformation of a star average with invariant probability measure
on its compact quotient admits normalized scalar continuation. -/
def KPNormalizedFlatStarIntertwiningProperties (μA : AdeleMeasure) : Prop :=
  letI := D.adelicTopology
  ∀ (ω : P →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ Λ' : Fin r → Fin r → ℂ → ℂ,
      (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
      (∀ i j : Fin r, i < j → (χ i j)⁻¹.IsCompletedLFunction (Λ' i j)) →
    ∀ (H : ∀ q, Subgroup (D.localCocycle q).Extension), IsKPLocalMaximalAbelianFamily D H →
      let Hs := kpAdelicLocalProduct D H
      let Q := kpStarQuotient D c σ H
      letI : MeasurableSpace Q := borel _
      CompactSpace Q →
      ∀ (hc : P ≤ Hs) (hT : Hs ≤ T) (χStar : Hs →* ℂˣ),
        IsKPStarCharacter D c σ Hs hc ω χStar →
        ∀ (μ : Measure Q), IsProbabilityMeasure μ → SMulInvariantMeasure Hs Q μ →
        ∀ (w : Equiv.Perm (Fin r)) (f : E → ℂ), f ∈ Γ ω →
        ∀ g : E,
          let fStar := kpSectionAverage π Hs S₀
            (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) χStar μ f
          HasKPNormalizedFlatIntertwiningContinuation n l w Λ Λ' (fun ν =>
            borelIntertwiningIntegral U μA w (flatBorelFamily π fStar ν) g)

/-- A finite sum of normalized scalar continuations of a flat star average gives
the normalized value of the original section. -/
theorem kpNormalizedFlatIntertwining_of_star [Finite A] {μA : AdeleMeasure}
    (hμA : IsCovolumeOneAdeleHaar μA)
    (hSvN : KPAdelicStoneVonNeumannProperties D c hOpen σ hσ ε)
    (hFact : KPFactorizableSectionsProperties D c hOpen hπ hA σ hσ ε)
    (hε : Function.Injective ε)
    (hSmax : T ⊓ Subgroup.centralizer (S₀ : Set E) = S₀)
    (hPcent : ∀ a ∈ P, ∀ b ∈ T, a * b = b * a)
    (hdecomp : ∀ (q : Langlands.Global.FinitePlace K),
      Sum.inl q ∈ kpNumberFieldTamePlaces (K := K) n →
      ∀ {x : (D.localCocycle (.inl q)).Extension}, x ∈ kpLocalTorusPreimage D (.inl q) →
        (∀ y ∈ D.liftedLevel (.inl q) ⊓ kpLocalTorusPreimage D (.inl q), Commute x y) →
          ∃ z ∈ kpLocalPowerCenterPreimage D c (.inl q),
            ∃ k ∈ D.liftedLevel (.inl q) ⊓ kpLocalTorusPreimage D (.inl q), x = z * k)
    (hStar : KPNormalizedFlatStarIntertwiningProperties D c hOpen hπ hA σ hσ ε μA) :
    KPNormalizedFlatIntertwiningProperties D c hOpen hπ hA σ hσ ε μA := by
  classical
  let := D.adelicTopology
  intro ω l hω hl χ hχ Λ Λ' hΛ hΛ' w f hf g
  by_cases hf0 : f = 0
  · subst f
    exact ⟨0, differentiableOn_const 0, fun ν _ _ => by
      simp [flatBorelFamily, borelIntertwiningIntegral, borelIntertwiningIntegrand]⟩
  obtain ⟨H, hH, hc, hT, χStar, hχStar, μ, hμ, hμinv, htransfer⟩ :=
    kpIntertwiningStarTransfer D c hOpen hπ hA σ hσ ε hSvN hFact hε hSmax hPcent hdecomp
      ω l hω hl w f hf hf0
  have hQ := compactSpace_kpStarQuotient D c H hdecomp σ hOpen hπ hH
  obtain ⟨F, hF⟩ := htransfer μA hμA g
  let diag := σ.comp (diagonalMatrixUnits K)
  have hvalue (t : Fin r → Kˣ) :=
    hStar ω l hω hl χ hχ Λ Λ' hΛ hΛ' H hH hQ hc hT χStar hχStar μ hμ hμinv w f hf (diag t * g)
  choose h hh using hvalue
  refine ⟨fun ν => ∑ t ∈ F, h t ν, DifferentiableOn.fun_sum (fun t _ => (hh t).1), ?_⟩
  intro ν hν hreg
  rw [hF ν hν, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => (hh t).2 ν hν hreg

end Langlands.KazhdanPatterson
