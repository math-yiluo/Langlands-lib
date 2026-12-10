import Langlands.Covering.GenuineBorelIwasawaHeight
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusMaximalAbelianProof
import Langlands.Covering.KazhdanPatterson.KPCoverBorelContinuationDomains
import Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof
import Langlands.Covering.KazhdanPatterson.KPIntertwiningStarTransfer
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientReductionProof
import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence
import Langlands.Covering.KazhdanPatterson.KPStarSelectedEntireContinuation
import Langlands.Covering.KazhdanPatterson.KPStarSelectedPlaceContinuation

/-! # Level-uniform continuation of compact-finite Borel intertwiners -/

noncomputable section

set_option autoImplicit false

open private rootComplement_open_dense from Langlands.Covering.KazhdanPatterson.KPUniformSphericalContinuation

namespace Langlands.KazhdanPatterson

open Set Filter Function Langlands.Analysis.Meromorphic _root_.MeasureTheory NumberField KTheory
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicCoordinateExhaustion
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open scoped Classical Manifold NNReal RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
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
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection (m + 1) K))

set_option hygiene false in
local notation "D₀" =>
  kpNumberFieldAdelicCocycleData (K := K) (n := n) (r := m + 1) hζ c hc ρ (J := J) hJ s hs
local notation "σ" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "hσ" => kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "p" => kpNumberFieldAdelicProjection D₀
local notation "V" => KTheory.NumberFieldPlace K
set_option quotPrecheck false in
local notation "E" => (D₀).cocycle.Extension
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "I(" w ")" => permutationInversions (m + 1) w
set_option quotPrecheck false in
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))

variable [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
  (ε : rootsOfUnity n K →* ℂˣ)

local notation "U" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
local notation "Γ" => kpEisensteinSections D₀ c σ hOpen hπ hA hσ

local notation "P" => kpPowerCenterPreimage D₀ c
local notation "AdeleMeasure" => @Measure (Adeles K) (borel (Adeles K))

private theorem inversion_lt {w : W} (i : I(w)) : i.val.1 < i.val.2 :=
  ((mem_permutationInversions_iff (m + 1) w i.val).mp i.property).1

/-- The selected-place entire numerator gives a common scalar meromorphy domain
for every compact-finite Borel section with the fixed inducing data. -/
def KPStarUniformIntertwiningStatement (μA : AdeleMeasure) : Prop :=
  letI := (D₀).adelicTopology
  KPStarSelectedEntireContinuationStatement hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μA →
  IsCovolumeOneAdeleHaar μA → Injective ε → 2 ≤ m + 1 →
  ∀ (ω : P →* ℂˣ) (l : Fin (m + 1) → ℝ),
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
    ∃ Z : {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2} → Set ℂ,
      (∀ q, IsClosed (Z q) ∧ IsNowhereDense (Z q)) ∧
      ∀ (w : W) (f : E → ℂ), f ∈ Γ ω → IsInfiniteCompactFinite p f →
        ∃ M' : (Fin (m + 1) → ℂ) → E → ℂ,
          (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin (m + 1) → ℂ) (fun ν => M' ν g)
            (kpScaledPositiveRootComplement n Z)) ∧
          IsKPIntertwiningContinuation p (borelIntertwiningIntegral U μA w) w f M'

set_option maxHeartbeats 2600000 in
theorem kpStarUniformIntertwining (μA : AdeleMeasure) :
    KPStarUniformIntertwiningStatement hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μA := by
  let D := D₀
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel _
  intro hSel hμA hε hr ω l hω hl
  let χ (i j : Fin (m + 1)) : HeckeCharacter K :=
    if hij : i < j then Classical.choose
      (kpWeil_exists_isKPRootPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ
        σ hσ ε ω hω hij.ne) else 1
  have hχ (i j : Fin (m + 1)) (hij : i < j) :
      IsKPRootPowerHeckeCharacter D c ω i j (χ i j) := by
    simp only [χ, dite_eq_left hij]
    exact Classical.choose_spec _
  choose Λ hΛ using fun i j => (χ i j).exists_isCompletedLFunction
  obtain ⟨Z, hZ, hassemble⟩ := kpUniformSphericalContinuation K (m + 1) n l χ Λ
    (fun i j _ => hΛ i j) (fun i j hij => (hχ i j hij).norm_onIdeles hl hij.ne)
  obtain ⟨hDo, hDd⟩ := rootComplement_open_dense n Z hZ
  refine ⟨Z, hZ, fun w f hf hfin => ?_⟩
  by_cases hf0 : f = 0
  · subst f
    refine ⟨fun _ => 0, fun g => ?_, isKPIntertwiningContinuation_zero U μA w⟩
    exact (isMeromorphicOn_const 0).restrict_domain hDo hDd (subset_univ _)
  have hSvN := kpAdelicStoneVonNeumann K n hζ (m + 1) c hc ρ J hJ s hs hcoeff hTor
    hOpen hπ ε hε
  have hFact := kpFactorizableSectionsStatement_holds K n hζ (m + 1) c hc ρ J hJ s hs
    hcoeff hTor hOpen hπ ε hε
  have hSmax := kpAdelicTorusMaximalAbelian.2 K n hζ (m + 1) c hc ρ J hJ s hs hcoeff hTor
  have hPcent := kpPowerCenterPreimage_commute_of_hcoeff hζ c hc ρ hJ s hs hcoeff
  have hdecomp := kpLocalTameTorus_decomposition_of_commutes hζ c hc ρ hJ s hs hcoeff
  obtain ⟨H, hH, hcH, hT, χStar, hχStar, μ, hμ, hμinv, htransfer⟩ :=
    kpIntertwiningStarTransfer D c hOpen hπ hA σ hσ ε hSvN hFact hε hSmax hPcent hdecomp
      ω l hω hl w f hf hf0
  let : MeasurableSpace (kpStarQuotient D c σ H) := borel _
  let := hμ
  have hfinite : IsFiniteMeasure μ := inferInstance
  have hcomp := compactSpace_kpStarQuotient D c H hdecomp σ hOpen hπ hH
  let ψ := kpSectionAverage p (kpAdelicLocalProduct D H) (kpRationalPowerCenterSubgroup D c σ)
    (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) χStar μ f
  obtain ⟨a, ha⟩ := D.coverMap_surjective ((σ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
  obtain ⟨B, hB⟩ := kpSectionAverageEulerFactorization hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ
    ε H hT hε hr hcomp hH hcH ω χStar l hχStar hω hl μ hμ hμinv μA hμA w
  have hroot (i : I(w)) :
      kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω
        (inversion_lt i).ne = χ i.val.1 i.val.2 := by
    apply HeckeCharacter.ext_onIdeles
    intro t
    rw [(hχ _ _ (inversion_lt i)).onIdeles_eq D c hA,
      kpAdelicPowerLiftComparison hζ c hc ρ hJ s hs hcoeff (inversion_lt i).ne t]
    rfl
  have hstar (g : E) : ∃ T : (Fin (m + 1) → ℂ) → ℂ,
      IsMeromorphicOn 𝓘(ℂ, Fin (m + 1) → ℂ) T (kpScaledPositiveRootComplement n Z) ∧
      EqOn T (fun ν => borelIntertwiningIntegral U μA w (flatBorelFamily p ψ ν) g)
        (kpEisensteinConvergenceSet l) := by
    obtain ⟨x, rfl⟩ := D.coverMap_surjective g
    let g := D.coverMap x
    obtain ⟨S₀, hS₀⟩ := hSel ω l hω hl χ hχ H hH hcomp hcH hT χStar hχStar
      μ hμ hμinv w f hf hfin a x ha
    obtain ⟨S, hsub, htame, haL, hxL, hφ, hfactor⟩ := hB f hf a x ha S₀
    let Jsel (ν : Fin (m + 1) → ℂ) : ℂ :=
      ∫ y in integralOutside I(w⁻¹) (finitePlacesOf S),
        kpIntertwiningSelectedFactor D hA S ψ ν w a x y ∂(Measure.pi fun _ : I(w⁻¹) => μA)
    let F (ν : Fin (m + 1) → ℂ) : ℂ := borelIntertwiningIntegral U μA w (flatBorelFamily p ψ ν) g
    have hint : kpEisensteinConvergenceSet l ⊆ kpFlatIntertwiningAbsoluteConvergenceSet
        D hOpen hπ hA σ hσ μA ψ w g := fun ν hν =>
      kpSectionAverageFlatIntertwining D c hOpen hπ hA σ hσ H hT ε
        hcomp hH hcH ω χStar l hχStar hω hl μ hfinite μA hμA f hf ν hν w g
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
    have hheight : Differentiable ℂ (fun ν : Fin (m + 1) → ℂ =>
        borelHeightCharacter (fun i => ν (w⁻¹ i)) t) :=
      (differentiable_borelHeightCharacter t).comp
        (differentiable_pi.2 fun i => differentiable_apply (w⁻¹ i))
    have hF : DifferentiableOn ℂ F (kpEisensteinConvergenceSet l) := by
      refine (hheight.differentiableOn.mul
        (differentiableOn_kpNormalizedIntertwining_flatBorelFamily_of_integrable D hOpen hπ
          hA σ hσ μA ψ w g hint)).congr fun ν _ => ?_
      exact borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ
        μA w (flatBorelFamily p ψ ν) ν ht
    refine hassemble w (finitePlacesOf S) F Jsel B hF ?_ (hS₀ S hsub htame haL hxL hφ)
    intro ν hν
    simpa only [hroot] using (hfactor ν hν.1 fun i hi => hν.2 ⟨i, hi⟩).2
  choose T hTm hTeq using hstar
  choose F hF using htransfer μA hμA
  let sumValue (g : E) : (Fin (m + 1) → ℂ) → ℂ :=
    ∑ d ∈ F g, T (σ (diagonalMatrixUnits K d) * g)
  have hJm (g : E) : IsMeromorphicOn 𝓘(ℂ, Fin (m + 1) → ℂ) (sumValue g)
      (kpScaledPositiveRootComplement n Z) :=
    IsMeromorphicOn.sum (F g) hDo hDd (fun d _ => hTm (σ (diagonalMatrixUnits K d) * g))
  have hJeq (g : E) (ν : Fin (m + 1) → ℂ) (hν : ν ∈ kpEisensteinConvergenceSet l) :
      borelIntertwiningIntegral U μA w (flatBorelFamily p f ν) g = sumValue g ν := by
    rw [hF g ν hν]
    simp only [sumValue, Finset.sum_apply]
    exact Finset.sum_congr rfl fun d _ => (hTeq (σ (diagonalMatrixUnits K d) * g) hν).symm
  let t (g : E) := (exists_isBorelIwasawaDiagonal (p g)).choose
  let M' (ν : Fin (m + 1) → ℂ) (g : E) :=
    (borelHeightCharacter (kpWeylParameter w ν) (t g))⁻¹ * sumValue g ν
  refine ⟨M', fun g => ?_, 1 + 2 * ∑ k, |l k|, fun ν hν G hG g t' ht' => ?_⟩
  · have hh := NormalizedCoefficient.differentiable_inv_borelHeightCharacter w (t g)
    have hm := (isMeromorphicOn_univ_of_differentiable hh).mul (hJm g)
    rw [Set.univ_inter] at hm
    exact hm
  · have ht := (exists_isBorelIwasawaDiagonal (p g)).choose_spec
    have hh : borelHeightCharacter (kpWeylParameter w ν) t' =
        borelHeightCharacter (kpWeylParameter w ν) (t g) :=
      (borelIwasawaHeightCharacter_eq_borelHeightCharacter _ ht').symm.trans
        (borelIwasawaHeightCharacter_eq_borelHeightCharacter _ ht)
    rw [hG.eq_flatBorelFamily, hJeq g ν (isKPEisensteinDominant_of_isKPRegularParameter l hν)]
    dsimp only [M']
    rw [hh, ← mul_assoc, mul_inv_cancel₀ (borelHeightCharacter_ne_zero _ _), one_mul]

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
