import Langlands.Covering.KazhdanPatterson.KPDivisorSectionCoefficient
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteLevel
import Langlands.Covering.KazhdanPatterson.KPRestrictedUnipotentLift
import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedBoundary
import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedEulerHolomorphy

/-! # The selected-place integral of a flat section on the simple-root line

See `KPSimpleDivisorSelectedEvaluation.md`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open Filter _root_.MeasureTheory NumberField IsDedekindDomain KTheory Langlands.Global
open Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic PrimitiveAdelicHeight
open GlobalClassFieldTheory.ClassFieldAxiom
open Langlands.Global.RankinSelbergGlobal.RectangleTate Langlands.Global.AdelicCoordinateExhaustion
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace

universe u

section RightLevel

variable {K A : Type u} [Field K] [NumberField K] [CommGroup A] {n r : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData
    (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
private theorem exists_uniform_flat_right_level (f : D.cocycle.Extension → ℂ)
    (hf : letI := D.adelicTopology; HasFiniteLevel (kpNumberFieldAdelicProjection D) f)
    (g : D.cocycle.Extension) :
    ∃ T : Finset (KTheory.NumberFieldPlace K), ∀ (ν : Fin r → ℂ) (y k : D.cocycle.Extension),
      k ∈ D.liftedLevelAway (T : Set (KTheory.NumberFieldPlace K)) →
      flatBorelFamily (kpNumberFieldAdelicProjection D) f ν (y * k * g) =
        flatBorelFamily (kpNumberFieldAdelicProjection D) f ν (y * g) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let p := kpNumberFieldAdelicProjection D
  let t (k : D.cocycle.Extension) := g⁻¹ * k * g
  let φ (y : D.cocycle.Extension) := f (y * g)
  have hp := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have ht : Tendsto t (𝓝 1) (𝓝 1) := by
    have h : Continuous t := (continuous_const.mul continuous_id).mul continuous_const
    simpa [t] using (h.continuousAt (x := 1)).tendsto
  have hφ : HasFiniteLevel p φ := hf.rightTranslation g
  have hEvent : ∀ᶠ k in 𝓝 (1 : D.cocycle.Extension),
      (AdelicGL.infinite K r (p k) = 1 → ∀ y, φ (y * k) = φ y) ∧
      (AdelicGL.infinite K r (p (t k)) = 1 → p (t k) ∈ standardCompact K r) :=
    hφ.and (ht.eventually (eventually_mem_standardCompact hp))
  obtain ⟨T, hT⟩ := D.exists_finset_liftedLevelAway_subset_of_mem_nhds_one hEvent
  refine ⟨T, fun ν y k hk => ?_⟩
  obtain ⟨x, hx, -, rfl⟩ := D.mem_liftedLevelAway_iff.mp hk
  have hkInf : AdelicGL.infinite K r (p (D.coverMap x)) = 1 :=
    D.infinite_kpNumberFieldAdelicProjection_coverMap hx
  have hConjInf : AdelicGL.infinite K r (p (t (D.coverMap x))) = 1 := by
    simp only [t, map_mul, map_inv, hkInf, mul_one, inv_mul_cancel]
  have hkv := hT hk
  have hc := congrFun
    (flatBorelFamily_comp_right_of_mem_standardCompact p ν f (hkv.2 hConjInf)) (y * g)
  change flatBorelFamily p (fun e => f (e * t (D.coverMap x))) ν (y * g) =
    flatBorelFamily p f ν (y * g * t (D.coverMap x)) at hc
  have he : y * g * t (D.coverMap x) = y * D.coverMap x * g := by simp [t, mul_assoc]
  rw [← he, ← hc, flatBorelFamily_eq_borelIwasawaHeightCharacter,
    flatBorelFamily_eq_borelIwasawaHeightCharacter, he]
  exact congrArg (_ * ·) (hkv.1 hkInf y)

end RightLevel

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)
local notation "p" => kpNumberFieldAdelicProjection D₀
local notation "V" => KTheory.NumberFieldPlace K
local notation "e" => _root_.IdeleGroup.equivAdeleRingUnits (K := K)
local notation "W" => kpSimpleCorootWeight (K := K) (n := n)

omit [NumberField K] [NeZero n] in
private theorem coefficient_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

variable [∀ v, TopologicalSpace ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v : Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (σ : RationalGL K r →*
    (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) (σ γ) = AdelicGL.rational K r γ)

local notation "U" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ coefficient_pow hσ
local notation "F" => fun (f : E → ℂ) (z : ℂ) => flatBorelFamily p f (kpSimpleDivisorParameter n z)

set_option maxHeartbeats 1250000 in
private theorem exists_selected_boundary
    (hcoeff : ∀ v : V, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
    {i j : Fin r} (hij : j.val = i.val + 1) (hne : i ≠ j)
    (hχ : IsKPRootPowerHeckeCharacter D₀ c ω i j 1)
    (f : E → ℂ) (hf : f ∈ kpEisensteinSections D₀ c σ hOpen hπ coefficient_pow hσ ω)
    (g : E) (seed' : Finset (Langlands.Global.FinitePlace K)) :
    ∃ S : Finset (Langlands.Global.FinitePlace K), seed' ⊆ S ∧
      (∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) ∧
      kpSimpleSelectedBoundarySum ⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩ D₀ hne S f g = f g := by
  classical
  let N : ℕ+ := ⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  by_cases hn : 1 < n
  · obtain ⟨S, hS, hStame, hne', coef, -, hcoef, hsum⟩ :=
      kpDivisorSectionCoefficient hζ c hc ρ hJ s hs hOpen hπ σ hσ hcoeff hn ε hε ω hω
        hij 1 hχ f hf 0 (by intro a; simp [HeckeCharacter.onIdeles]) g seed'
    refine ⟨S, hS, hStame, ?_⟩
    have hB := kpSimpleSelectedBoundary N D₀ hne S hζ hStame f g coef (by
      intro b
      simpa [N, kpSimpleCorootWeight, flatBorelFamily_zero] using hcoef b)
    rw [hB, hsum, flatBorelFamily_zero]
    let a : ℂ := (n : ℂ) ^ KummerTheory.totalPlaceCard (K := K) S
    have ha : a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    change a⁻¹ * (a * f g) = f g
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  · have h1 : n = 1 := by have := NeZero.ne n; omega
    have htame : ∀ v ∉ seed', Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n := by
      intro v _
      simp [h1, kpNumberFieldTamePlaces]
    refine ⟨seed', Finset.Subset.rfl, htame, ?_⟩
    let coef : SupportedRootClasses K N seed' → ℂ := fun _ => f g
    have hOne : kpAdelicCorootLift D₀ hne (1 : Ideles K) = 1 := by
      simpa only [inv_mul_cancel, inv_one] using
        (kpAdelicWeylRootLift_inv_mul D₀ hA hne (1 : Ideles K)).symm
    have hB := kpSimpleSelectedBoundary N D₀ hne seed' hζ htame f g coef (by
      intro b
      have hb : (b : _root_.IdeleGroup K) ^ n * 1 = b := by simp [h1]
      have h := kpSimpleCorootPowerCovariance hζ c hc ρ hJ s hs hOpen hπ σ hσ
        hcoeff ω hne hij hχ f hf 1 (b : _root_.IdeleGroup K) 0 g
      simp only [hb, kpSimpleDivisorParameter_zero, flatBorelFamily_zero, map_one, inv_one,
        hOne, one_mul, Units.val_one] at h
      exact h.symm)
    have hcard : Nat.card (SupportedRootClasses K N seed') = 1 := by
      have h := card_supportedIdeleQuotient_eq_power_two_totalPlaceCard N hζ seed' ∅ (by
        intro v hv
        have hv' : (v.asIdeal : Ideal (𝓞 K)) ∣ ⊤ := by simpa [N, h1] using hv
        exact (v.isPrime.ne_top (eq_top_iff.mpr (Ideal.le_of_dvd hv'))).elim)
      simpa [N, h1] using h
    let : Subsingleton (SupportedRootClasses K N seed') := (Nat.card_eq_one_iff_unique.mp hcard).1
    let : Unique (SupportedRootClasses K N seed') := uniqueOfSubsingleton 1
    rw [hB, finsum_unique]
    simp [N, h1, coef]

set_option maxHeartbeats 600000 in
/-- The selected Euler-normalized integral of the flat family has right limit
`f g` when the base simple-root character is trivial. The selected set can
contain any prescribed finite set, and the restricted adelic integral has the
same value as the product integral up to the reciprocal covolume. -/
def KPSimpleDivisorSelectedEvaluationStatement : Prop :=
  (∀ v : V, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ), IsKPEisensteinCharacter D₀ c σ ε ω →
  ∀ {i j : Fin r}, j.val = i.val + 1 → IsKPRootPowerHeckeCharacter D₀ c ω i j 1 →
  ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ coefficient_pow hσ ω, ∀ (g : E),
  ∀ seed : Finset (Langlands.Global.FinitePlace K),
  ∃ (S : Finset (Langlands.Global.FinitePlace K)) (hne : i ≠ j), seed ⊆ S ∧
    (∀ v ∉ kpRootLevelPlaces S, v ∈ kpNumberFieldTamePlaces n) ∧
    (∀ (z : ℂ) (y k : E), k ∈ (D₀).liftedLevelAway (kpRootLevelPlaces S) →
      F f z (y * k * g) = F f z (y * g)) ∧
    ∀ (ν : ∀ v : S, Measure (FiniteCompletion K v.1)) [∀ v, (ν v).IsAddHaarMeasure],
    (∀ v, ν v (v.1.adicCompletionIntegers K) = 1) →
    let J := kpSimpleSelectedEulerValue D₀ hne S ν f g
    DifferentiableOn ℂ J {z : ℂ | 0 < z.re} ∧
    Tendsto (fun u : ℝ => J (u : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (f g)) ∧
    ∀ (μ : @Measure (Adeles K) (borel (Adeles K))), IsCovolumeOneAdeleHaar μ →
    ∀ z : ℂ,
      letI := (D₀).adelicTopology
      letI : MeasurableSpace (Adeles K) := borel _
      let ι := permutationInversions r (Equiv.swap i j)⁻¹
      kpSelectedEulerProductRatio S z *
        (∫ Y in integralOutside ι S, borelIntertwiningIntegrand U (Equiv.swap i j) (F f z) g Y
          ∂(Measure.pi fun _ : ι => μ)) = (kpSelectedPlaceCovolume K : ℂ)⁻¹ * J z

set_option maxHeartbeats 1500000 in
/-- Evaluate the selected boundary sum and compare its integral with the restricted adelic integral. -/
theorem kpSimpleDivisorSelectedEvaluation :
    KPSimpleDivisorSelectedEvaluationStatement hζ c hc ρ hJ s hs hOpen hπ σ hσ := by
  intro hcoeff ε hε ω hω i j hij hχ f hf g seed
  classical
  let := (D₀).adelicTopology
  let := (D₀).adelic_isTopologicalGroup hOpen
  let : MeasurableSpace (Adeles K) := borel _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  have hne : i ≠ j := by rintro rfl; omega
  let N : ℕ+ := ⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hfInd := (mem_borelInducedFunctions p U _ _ ω f).mp (Submodule.mem_inf.mp hf).1
  have hF0 : F f 0 = f := by simp
  have hcov := kpSimpleCorootPowerCovariance hζ c hc ρ hJ s hs hOpen hπ σ hσ
    hcoeff ω hne hij hχ f hf
  obtain ⟨T, hT⟩ := exists_uniform_flat_right_level D₀ hOpen hπ f hfInd.2.2.1 g
  let seed' := seed ∪ T.toLeft
  have hChoose := exists_selected_boundary hζ c hc ρ hJ s hs hOpen hπ σ hσ
    hcoeff ε hε ω hω hij hne hχ f hf g seed'
  obtain ⟨S, hS, hStame, hBoundary⟩ := hChoose
  have hS' : ∀ v ∉ kpRootLevelPlaces S, v ∈ kpNumberFieldTamePlaces n := by
    rintro (v | v) hv
    · exact hStame v hv
    · exact (hv trivial).elim
  have hright (z : ℂ) (y k : E) (hk : k ∈ (D₀).liftedLevelAway (kpRootLevelPlaces S)) :
      F f z (y * k * g) = F f z (y * g) := by
    apply hT (kpSimpleDivisorParameter n z) y k
    obtain ⟨x, hx, hxs, rfl⟩ := (D₀).mem_liftedLevelAway_iff.mp hk
    refine (D₀).mem_liftedLevelAway_iff.mpr ⟨x, hx, fun v hv => hxs v ?_, rfl⟩
    cases v with
    | inl v => exact hS (Finset.mem_union_right seed (Finset.mem_toLeft.mpr hv))
    | inr _ => trivial
  have hF (z : ℂ) : F f z ∈ kpEisensteinSections D₀ c σ hOpen hπ coefficient_pow hσ
      (kpEisensteinTwist D₀ c (kpSimpleDivisorParameter n z) ω) :=
    flatBorelFamily_mem_kpEisensteinSections D₀ c hOpen hπ coefficient_pow σ hσ hf _
  have hdiag (z : ℂ) (b : Fin r → Kˣ) (y : E) :
      F f z (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K b) * y) = F f z y :=
    (mem_rationalTorusInvariantFunctions σ (F f z)).mp (Submodule.mem_inf.mp (hF z)).2 b y
  have hupper (z : ℂ) (X : Matrix (Fin r) (Fin r) (Adeles K)) (y : E) :
      F f z (borelUnipotentLift U X * y) = F f z y := by
    let L := kpRestrictedUpperUnipotentLift D₀ hA
    have hL : IsCompatibleBorelLift U L := isCompatibleBorelLift_kpRestrictedUpperUnipotentLift D₀ hA U
    rw [borelUnipotentLift_eq_compatible U L hL]
    exact invariant_borelLift_of_block U L hL (F f z)
      (((mem_borelInducedFunctions p U _ _ _ (F f z)).mp (Submodule.mem_inf.mp (hF z)).1).2.2.2.2) _ _
  have hp := kpNumberFieldAdelicProjection_continuous D₀ hOpen hπ
  let q (x : ℂ × E) : (Fin r → ℂ) × E := (kpSimpleDivisorParameter n x.1, x.2)
  have hq : Continuous q :=
    ((differentiable_kpSimpleDivisorParameter n r).continuous.comp continuous_fst).prodMk continuous_snd
  have hG : Continuous (Function.uncurry (F f)) := by
    have h := (continuous_flatBorelFamily hp hfInd.1).comp hq
    exact h
  refine ⟨S, hne, (Finset.subset_union_left (s₂ := T.toLeft)).trans hS, hS', hright, ?_⟩
  intro ν hνHaar hν J₀
  have htame (v : V) (hv : v ∉ kpSelectedCoverPlaces S) : v ∈ kpNumberFieldTamePlaces n :=
    hS' v (by rwa [← coe_kpSelectedCoverPlaces])
  have hRight (z : ℂ) (y k : E) (hk : k ∈ (D₀).liftedLevelAway (kpSelectedCoverPlaces S : Set V)) :
      F f z (y * k * g) = F f z (y * g) := hright z y k (by rwa [← coe_kpSelectedCoverPlaces])
  obtain ⟨hInt, hLim⟩ := kpSimpleSelectedEulerIntegral D₀ hne S ν (σ := σ) U hσ hA hij.symm
    htame hOpen hπ hζ hν (F f) g hG hdiag hupper hRight (fun z a b y => hcov a b z y)
  change Tendsto (fun t : ℝ => J₀ ((n : ℂ) * t)) (𝓝[>] (0 : ℝ))
    (𝓝 (kpSimpleSelectedBoundarySum N D₀ hne S (F f 0) g)) at hLim
  rw [hF0, hBoundary] at hLim
  have hn : 0 < (n : ℝ) := by exact_mod_cast N.pos
  have hScale : Tendsto (fun u : ℝ => u / n) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h := (continuous_id.div_const (n : ℝ)).continuousAt (x := 0)
      simpa only [id_eq, zero_div] using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with u hu
      exact div_pos hu hn
  refine ⟨kpSimpleSelectedEulerHolomorphy D₀ hne S ν f g hInt, ?_, ?_⟩
  · have hEq (u : ℝ) : (n : ℂ) * ((u / n : ℝ) : ℂ) = u := by
      push_cast
      field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)]
    simpa only [Function.comp_def, hEq] using hLim.comp hScale
  · intro μ hμ z
    dsimp only
    have hcont : Continuous (F f z) := continuous_flatBorelFamily_apply hp hfInd.1 _
    rw [kpSetIntegralSimpleSelectedBruhat D₀ U hσ hA hOpen hπ hij.symm hne S hS'
      hμ ν hν (F f z) g hcont (hdiag z) (hupper z) (hright z)]
    let G := kpSimpleSelectedProductIntegrand D₀ hne S (F f z) g
    have hm := measurePreserving_kpSelectedProductCoordinates S ν (fun v => inferInstance)
    have hInteg := hm.integral_comp (kpSelectedProductCoordinates S).toMeasurableEquiv.measurableEmbedding G
    have hEq (x : mixedEmbedding.mixedSpace K × (∀ v : S, FiniteCompletion K v.1)) :
        G (kpSelectedProductCoordinates S x) = F f z (kpSimpleSelectedBruhatRemainder D₀ hne
          (kpSelectedCoverPlaces S) ∅ (kpSelectedCoverCoordinates S x) * g) := by
      simp only [G, kpSimpleSelectedProductIntegrand, kpSelectedProductToCover_comp]
    change (∫ x, G (kpSelectedProductCoordinates S x) ∂kpSelectedPlaceMeasure ν) = _ at hInteg
    simp only [hEq] at hInteg
    rw [hInteg, Complex.ofReal_inv]
    exact mul_left_comm _ _ _

end Langlands.KazhdanPatterson.WeilHilbertSymbol
