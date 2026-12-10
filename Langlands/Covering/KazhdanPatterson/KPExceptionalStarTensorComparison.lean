import Langlands.Covering.KazhdanPatterson.KPExceptionalStarFactorizationStatement
import Langlands.Covering.KazhdanPatterson.KPLongIntertwiningGlobalFactor
import Langlands.Covering.KazhdanPatterson.KPFlatTensorSphericalFactors
import Langlands.Covering.KazhdanPatterson.KPStarLongIntertwiningHolomorphy
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers

/-! # The long comparison for exceptional star tensors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set _root_.MeasureTheory NumberField Langlands.Global Langlands.GeneralLinear
open GlobalClassFieldTheory.Reciprocity Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical NNReal

attribute [local instance] trivialCoefficientAction

universe u

set_option hygiene false in
local notation "V" => KTheory.NumberFieldPlace K

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : V, (typeASteinbergProjection (m + 1) (KTheory.placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup (m + 1) (KTheory.placeCompletion K v)))
  (ρ : ∀ v : V, (typeASteinbergProjection (m + 1) (KTheory.placeCompletion K v)).ker →*
    rootsOfUnity n K)
  {J : ∀ v : V, Subgroup (Matrix.SpecialLinearGroup (Fin (m + 1 + 1))
    (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : V, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : V) (α : TypeARoot (m + 1 + 1)) (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "p" => kpNumberFieldAdelicProjection D₀

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (m + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K (m + 1) γ)

set_option hygiene false in
local notation "U" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ

local notation "places(" S ")" => Finset.disjSum S (Finset.univ : Finset (NumberField.InfinitePlace K))

local notation "w₀" => (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
local notation "roots₊" => (Finset.univ.filter (fun ij : Fin (m + 1) × Fin (m + 1) =>
  Prod.fst ij < Prod.snd ij))

set_option maxHeartbeats 1500000 in
include hcoeff in
/-- The completed long comparison for a supplied exceptional star tensor. The restricted
integral detects nonvanishing throughout the positive chamber. -/
theorem exists_kpExceptionalStarTensorLongComparison
    (hr : 2 ≤ m + 1) (H : ∀ v, Subgroup ((D₀).localCocycle v).Extension)
    (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    (hC : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H)
    (hT : kpAdelicLocalProduct D₀ H ≤ kpAdelicTorusPreimage D₀)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
    (hExc : IsKPAdelicExceptionalCharacter D₀ c ω)
    (ω' : kpAdelicLocalProduct D₀ H →* ℂˣ)
    (hω' : IsKPStarCharacter D₀ c σ (kpAdelicLocalProduct D₀ H) hC ω ω')
    {l : Fin (m + 1) → ℝ} (hl : IsKPEisensteinExponent D₀ c ω l)
    (χ : Fin (m + 1) → Fin (m + 1) → HeckeCharacter K)
    (hχ : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j))
    (Λ : Fin (m + 1) → Fin (m + 1) → ℂ → ℂ)
    (hΛ : ∀ i j, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (S : Finset (Global.FinitePlace K))
    (hS : ∀ q ∉ S, (Sum.inl q : V) ∈ kpNumberFieldTamePlaces n)
    (hLH : ∀ q ∉ S, (D₀).liftedLevel (.inl q) ⊓ kpLocalTorusPreimage D₀ (.inl q) ≤ H (.inl q))
    (f : (D₀).cocycle.Extension → ℂ) (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hf : f ∈ (letI := (D₀).adelicTopology; borelInducedFunctions p U (kpAdelicLocalProduct D₀ H)
      (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)) ω'))
    (hf₀ : ∃ x : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x) ≠ 0)
    (hF : ∀ v ∉ places(S), ∀ z ∈ (D₀).liftedLevel v, F v z = 1)
    (hprod : ∀ x : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    (hlevel : ∀ y ∈ (D₀).liftedLevelAway (↑places(S) : Set V), ∀ g, f (g * y) = f g)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ) :
    ∃ (E : (D₀).cocycle.Extension → (Fin (m + 1) → ℂ) → ℂ),
      (∀ x, DifferentiableOn ℂ (E x) (kpExceptionalIntertwiningChamber l)) ∧
      (∀ x xb : (D₀).RestrictedLocalCovers,
        (D₀).coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K w₀))⁻¹ →
        ∀ T, kpLongIntertwiningIntegralPlaceSet D₀ S x xb ⊆ T →
          ∀ ν ∈ kpExceptionalIntertwiningChamber l,
            E ((D₀).coverMap x) ν ≠ 0 ↔
              kpPlaceSetNormalizedLongIntertwining D₀ hOpen hπ hA σ hσ μ T f ν ((D₀).coverMap x) ≠ 0) ∧
      (∃ B : ℝ, ∀ ν ∈ kpLongIntertwiningComparisonSet l n B,
        (∏ ij ∈ roots₊, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) ≠ 0 ∧
        ∀ x : (D₀).cocycle.Extension,
          (∏ ij ∈ roots₊, Λ ij.1 ij.2 (1 + n * (ν ij.1 - ν ij.2))) *
            kpNormalizedIntertwining D₀ hOpen hπ hA σ hσ μ w₀ (flatBorelFamily p f ν) ν x =
          (∏ ij ∈ roots₊, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) * E x ν) ∧
      ∀ ν ∈ kpEisensteinConvergenceSet l,
        (∀ ij ∈ roots₊, AnalyticAt ℂ (Λ ij.1 ij.2) (n * (ν ij.1 - ν ij.2)) ∧
          AnalyticAt ℂ (Λ ij.1 ij.2) (1 + n * (ν ij.1 - ν ij.2))) →
        ∀ x : (D₀).cocycle.Extension,
          (∏ ij ∈ roots₊, Λ ij.1 ij.2 (1 + n * (ν ij.1 - ν ij.2))) *
            kpNormalizedIntertwining D₀ hOpen hπ hA σ hσ μ w₀ (flatBorelFamily p f ν) ν x =
          (∏ ij ∈ roots₊, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) * E x ν := by
  let := (D₀).adelicTopology
  have hla : StrictAnti l := by
    intro i j hij
    have hgap := hExc.natCast_mul_sub_eq hl hij.le
    have hpos : 0 < (j.val : ℝ) - i.val := sub_pos.mpr (by exact_mod_cast hij)
    exact sub_pos.mp (pos_of_mul_pos_right (hgap ▸ hpos) (Nat.cast_nonneg n))
  let k (i j : Fin (m + 1)) := j.val - i.val
  have hk (i j : Fin (m + 1)) (hij : i < j) : (k i j : ℝ) = n * (l i - l j) := by
    change ((j.val - i.val : ℕ) : ℝ) = n * (l i - l j)
    rw [Nat.cast_sub hij.le, hExc.natCast_mul_sub_eq hl hij.le]
  choose μv hμv using (exists_isKPPlaceHaar (K := K))
  have hfcont := ((mem_borelInducedFunctions p U _ _ ω' f).mp hf).1
  have hbound := WeilHilbertSymbol.hasKPEisensteinSphericalBound_of_star_pureTensor
    hζ c hc ρ hJ s hs hcoeff hOpen hπ hA hσ hε hω.2.1 hl hH hω' hf places(S) F hF hprod hlevel
  have hint (x : (D₀).cocycle.Extension) :=
    kpEisensteinConvergenceSet_subset_kpFlatIntertwiningAbsoluteConvergenceSet
      D₀ hOpen hπ hA σ hσ μ hμ hfcont hbound w₀ x
  obtain ⟨E, B, hdiff, hne, hcmp⟩ :=
    exists_kpLongIntertwiningGlobalFactor D₀ hOpen hπ hA σ hσ c hl hla hC
      (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)) hω' hf μ hμ.1 χ Λ hΛ k hk
      (fun i j hij => kpWeil_onIdeles_eq_full_pow
        hζ c hc ρ hJ s hs hcoeff ω hExc hij (hχ i j hij)) S hS μv hμv
      (fun ν hν => ⟨kpFlatLocalTensorFactor D₀ F ν,
        kpFlatLocalTensorFactor_spherical_comparison hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ
          hr H hH hC hT ε hε ω hω ω' hω' hl χ hχ S hS hLH f F hf hf₀ hF hprod hlevel ν
          (kpEisensteinConvergenceSet_subset_kpExceptionalIntertwiningChamber l hν) μv hμv⟩)
      (fun ν hν x => hint x hν)
  refine ⟨E, hdiff, hne, ⟨B, hcmp⟩, fun ν hν hreg x => ?_⟩
  exact kpLongIntertwining_completed_comparison_of_comparison hla n B Λ
    (fun i j hij => (hΛ i j hij).1)
    (differentiableOn_kpNormalizedIntertwining_flatBorelFamily_of_integrable
      D₀ hOpen hπ hA σ hσ μ f w₀ x (hint x)) (hdiff x) (fun z hz => (hcmp z hz).2 x) hν hreg

end Langlands.KazhdanPatterson
