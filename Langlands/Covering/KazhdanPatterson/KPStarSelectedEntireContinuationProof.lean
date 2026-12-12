import Langlands.Covering.KazhdanPatterson.KPStarSelectedEntireContinuationApplication
import Langlands.Covering.KazhdanPatterson.KPSelectedTensorIntegral

/-! # Entire continuation of the selected star integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Function _root_.MeasureTheory KTheory
open NumberField hiding FinitePlace
open Langlands.Global hiding InfinitePlace
open Langlands.GeneralLinear Langlands.Global.AdelicCoordinateExhaustion
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical NNReal RestrictedProduct

open Langlands.LocalFactor.Archimedean IsDedekindDomain _root_.Topology
open Langlands.Global.RankinSelbergGlobal.RectangleTate

open private realComplexPlaceEquiv from
  Langlands.Covering.KazhdanPatterson.KPSelectedPlaceProduct

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace
  completionSecondCountable

universe u

section

variable {K : Type u} [Field K] [NumberField K]

private theorem eq_coverPlaces_of_subset {S : Finset (KTheory.NumberFieldPlace K)}
    (hS : kpSelectedCoverPlaces (∅ : Finset (FinitePlace K)) ⊆ S) :
    S = kpSelectedCoverPlaces (finitePlacesOf S) := by
  ext q
  rcases q with v | v
  · exact mem_finitePlacesOf.symm.trans Finset.inl_mem_disjSum.symm
  · have h₀ : Sum.inr v ∈ kpSelectedCoverPlaces (∅ : Finset (FinitePlace K)) :=
      Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
    exact iff_of_true (hS h₀) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))

private def kpSelectedIntegerCompacts (v : FinitePlace K) :
    TopologicalSpace.PositiveCompacts (FiniteCompletion K v) :=
  ⟨⟨v.adicCompletionIntegers K, isCompact_adicCompletionIntegers K v⟩, by
    change (interior (v.adicCompletionIntegers K : Set (FiniteCompletion K v))).Nonempty
    have hopen : IsOpen (v.adicCompletionIntegers K : Set (FiniteCompletion K v)) :=
      Valued.isOpen_valuationSubring (FiniteCompletion K v)
    rw [hopen.interior_eq]
    exact ⟨0, zero_mem _⟩⟩

private theorem kpSelectedRootDenominator_prod (χ : HeckeCharacter K)
    (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)
    (T : Finset (FinitePlace K)) (z : ℂ) :
    (∏ q : kpSelectedCoverPlaces T, kpSelectedRootDenominator χ dR dC z q.val) =
      kpSphericalComplementDenominator χ dR dC T z := by
  let F := kpSelectedRootDenominator χ dR dC z
  let e := kpSelectedCoverIndexEquiv T
  have hCover : (∏ q : kpSelectedCoverPlaces T, F q.val) =
      (∏ v : InfinitePlace K, F (Sum.inr v)) * ∏ v : T, F (Sum.inl v.val) := by
    calc
      _ = ∏ q : KPSelectedProductIndex T, F (e.symm q).val :=
        Fintype.prod_equiv e _ _ fun q => by rw [Equiv.symm_apply_apply]
      _ = _ := by rw [Fintype.prod_sum_type]; rfl
  let eArch := realComplexPlaceEquiv (K := K)
  have hInfinite : (∏ v : InfinitePlace K, F (Sum.inr v)) =
      (∏ v, (dR v).lFactor.denominator z) * ∏ v, (dC v).lFactor.denominator z := by
    calc
      _ = ∏ q : {v : InfinitePlace K // v.IsReal} ⊕ {v : InfinitePlace K // v.IsComplex},
          F (Sum.inr (eArch q)) := (Fintype.prod_equiv eArch _ _ fun _ => rfl).symm
      _ = _ := by
        rw [Fintype.prod_sum_type]
        congr 1
        · apply Finset.prod_congr rfl
          intro v _
          change F (Sum.inr v.val) = _
          simp [F, kpSelectedRootDenominator, v.property]
        · apply Finset.prod_congr rfl
          intro v _
          change F (Sum.inr v.val) = _
          simp [F, kpSelectedRootDenominator, InfinitePlace.not_isReal_iff_isComplex.mpr v.property]
  change (∏ q : kpSelectedCoverPlaces T, F q.val) = _
  rw [hCover, hInfinite, kpSphericalComplementDenominator]
  congr 1
  exact Finset.prod_attach T (fun v => 1 - HeckeEulerProduct.coeff χ v z)

end

namespace WeilHilbertSymbol

section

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
local notation "I(" w ")" => permutationInversions (m + 1) w
set_option quotPrecheck false in
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))

variable [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
  (ε : rootsOfUnity n K →* ℂˣ)

local notation "AdeleMeasure" => @Measure (Adeles K) (borel (Adeles K))

private local instance (q : V) : MeasurableSpace (placeCompletion K q) := borel _
private local instance : MeasurableSpace (Adeles K) := borel _

set_option maxHeartbeats 3200000 in
private theorem selectedEntireContinuation (μA : AdeleMeasure)
    (hμA : IsCovolumeOneAdeleHaar μA) (hε : Function.Injective ε) :
    KPStarSelectedEntireContinuationStatement.{u} hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μA := by
  classical
  dsimp only [KPStarSelectedEntireContinuationStatement]
  intro ω l hω hl χ hχ H hH hQ hcH hT χStar hStar μ hμ hμinv w f hf hK a x ha
  let := (D₀).adelicTopology
  let := (D₀).adelic_isTopologicalGroup hOpen
  let Q := kpStarQuotient D₀ c σ H
  let Hs := kpAdelicLocalProduct D₀ H
  let : MeasurableSpace Q := borel _
  let : CompactSpace Q := hQ
  let : IsProbabilityMeasure μ := hμ
  let : SMulInvariantMeasure Hs Q μ := hμinv
  let hB := hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)
  let ψ := kpSectionAverage p Hs (kpRationalPowerCenterSubgroup D₀ c σ) hB χStar μ f
  refine ⟨kpSelectedCoverPlaces (∅ : Finset (FinitePlace K)), ?_⟩
  intro S hS _ _ _
  generalize hTfin : finitePlacesOf S = T
  have hcover : S = kpSelectedCoverPlaces T := by rw [← hTfin]; exact eq_coverPlaces_of_subset hS
  subst S
  clear hTfin
  intro hTensor
  obtain ⟨φ, Φ, hΦsph, hψ⟩ := hTensor
  have hΦ : ∀ q ∉ kpSelectedCoverPlaces T, Φ q 1 = 1 := fun q hq => (hΦsph q hq).2.1
  obtain ⟨A, e, he, hφ⟩ := kpSectionAverageSelectedTensor D₀ hOpen hπ c hA σ hσ H hT χStar μ
    (inferInstance : Finite (rootsOfUnity n K)) hQ (inferInstance : IsFiniteMeasure μ) hμinv
    hH hcH ω hStar f hf hK (kpSelectedCoverPlaces T) φ Φ hΦ hψ
  let μfin (v : FinitePlace K) := Measure.addHaarMeasure (kpSelectedIntegerCompacts v)
  let : ∀ v, (μfin v).IsAddHaarMeasure := fun v =>
    inferInstanceAs (Measure.addHaarMeasure (kpSelectedIntegerCompacts v)).IsAddHaarMeasure
  have hμfin (v : T) : μfin v.val (v.val.adicCompletionIntegers K) = 1 :=
    Measure.addHaarMeasure_self (K₀ := kpSelectedIntegerCompacts v.val)
  have ha' : p ((D₀).coverMap a) =
      (AdelicGL.rational K (m + 1) (GroupScheme.GeneralLinear.permGL K w))⁻¹ := by
    rw [ha, map_inv, hσ]
  intro dR dC hdR hdC
  choose G hG hval using fun (k : ∀ q : kpSelectedCoverPlaces T, ((D₀).localCocycle q.val).Extension)
      (q : kpSelectedCoverPlaces T) =>
    kpSelectedStarSliceEntire hζ c hc ρ hJ s hs hcoeff hOpen hπ hσ hε H hH hω hl χ hχ
      hcH hT hStar μ hf hK w a x ha' φ Φ hΦ hψ μfin dR dC hdR hdC q (e q (k q)) (he q (k q))
  let C : ℂ := (((kpSelectedPlaceCovolume K)⁻¹ ^ Fintype.card ↥I(w⁻¹) : ℝ) : ℂ)
  refine ⟨0, fun ν => C * ∑ k ∈ A, φ k * ∏ q, G k q ν, ?_, ?_⟩
  · apply Differentiable.const_mul
    apply Differentiable.fun_sum
    intro k _
    apply Differentiable.const_mul
    generalize (Finset.univ : Finset (kpSelectedCoverPlaces T)) = places
    induction places using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty]
        exact differentiable_const _
    | insert q places hq ih =>
        simpa only [Finset.prod_insert hq] using (hG k q).fun_mul ih
  · intro ν hν
    have hint (k) (_ : k ∈ A) (q : kpSelectedCoverPlaces T) := (hval k q ν hν.1).1
    have hψ' (z : (D₀).RestrictedLocalCovers) : ψ ((D₀).coverMap z) =
        (∑ k ∈ A, φ k * ∏ q, e q (k q) (z q.val)) *
          ∏ᶠ q : {q // q ∉ kpSelectedCoverPlaces T}, Φ q.val (z q.val) := by
      exact (hψ z).trans (congrArg (fun t => t * _) (hφ (fun q => z q.val)))
    have hIntegral := kpSetIntegralSelectedTensor μfin D₀ hA A φ T μA hμA hμfin ψ
      (fun k q => e q (k q)) Φ hΦ hψ' ν w a x hint
    let δ (q : kpSelectedCoverPlaces T) (i : I(w)) : ℂ :=
      kpSelectedRootDenominator (χ i.val.1 i.val.2) (dR i) (dC i)
        ((n : ℂ) * (ν i.val.1 - ν i.val.2)) q.val
    let d : ℂ := ∏ i : I(w), kpSphericalComplementDenominator (χ i.val.1 i.val.2) (dR i) (dC i)
      T ((n : ℂ) * (ν i.val.1 - ν i.val.2))
    change _ = d * (∫ y in integralOutside I(w⁻¹) T,
      kpIntertwiningSelectedFactor D₀ hA (kpSelectedCoverPlaces T) ψ ν w a x y
        ∂(Measure.pi fun _ : I(w⁻¹) => μA))
    rw [hIntegral]
    have hd : (∏ q : kpSelectedCoverPlaces T, ∏ i : I(w), δ q i) = d := by
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun i _ => kpSelectedRootDenominator_prod _ _ _ _ _
    let Jloc (k : ∀ q : kpSelectedCoverPlaces T, ((D₀).localCocycle q.val).Extension)
        (q : kpSelectedCoverPlaces T) :=
      ∫ X, kpIntertwiningLocalFactor D₀ hA ν w a x q.val (e q (k q)) X
        ∂(Measure.pi fun _ : I(w⁻¹) => kpSelectedCoverHaar μfin q.val)
    have hGν (k) (q : kpSelectedCoverPlaces T) : G k q ν = (∏ i : I(w), δ q i) * Jloc k q :=
      (hval k q ν hν.1).2
    change C * (∑ k ∈ A, φ k * ∏ q, G k q ν) = d * (C * ∑ k ∈ A, φ k * ∏ q, Jloc k q)
    calc
      _ = C * ∑ k ∈ A, d * (φ k * ∏ q, Jloc k q) := by
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        simp_rw [hGν, Finset.prod_mul_distrib, hd]
        ring
      _ = _ := by
        rw [← Finset.mul_sum]
        ring

end

/-- The selected integral of a compact-finite star average has an entire numerator
with the prescribed reciprocal Euler and archimedean factors. -/
theorem kpStarSelectedEntireContinuation : KPStarSelectedEntireContinuationApplicationStatement.{u} :=
  @selectedEntireContinuation

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
