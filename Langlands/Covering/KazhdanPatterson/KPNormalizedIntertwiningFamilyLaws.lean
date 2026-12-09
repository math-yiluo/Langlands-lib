import Langlands.Covering.KazhdanPatterson.KPNormalizedCoefficientDivisorReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinSmallRank
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # Uniqueness and the identity operator for normalized Kazhdan–Patterson intertwiners -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "Weyl" => Equiv.Perm (Fin r)

private abbrev normalizedStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

private abbrev dominantParameter (l : Fin r → ℝ) (ν : V) : Prop :=
  IsKPEisensteinDominant (fun i => l i + (ν i).re)

private abbrev normalizationRegular (n : ℕ)
    (Λ Λ' : Fin r → Fin r → ℂ → ℂ) (w : Weyl) (ν : V) : Prop :=
  ∀ p ∈ permutationInversions r w,
    AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
      AnalyticAt ℂ (Λ' p.1 p.2) (1 - n * (ν p.1 - ν p.2)) ∧
      Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2)) ≠ 0

private theorem eqOn_strip_of_eq_on_dominant_regular {l : Fin r → ℝ}
    {χ : Fin r → Fin r → HeckeCharacter K} {Λ Λ' : Fin r → Fin r → ℂ → ℂ}
    (hΛ : ∀ i j, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (hΛ' : ∀ i j, i < j → (χ i j)⁻¹.IsCompletedLFunction (Λ' i j))
    (w : Weyl) {H H' : V → ℂ}
    (hH : DifferentiableOn ℂ H (normalizedStrip n l))
    (hH' : DifferentiableOn ℂ H' (normalizedStrip n l))
    (heq : ∀ ν, dominantParameter l ν → normalizationRegular n Λ Λ' w ν → H ν = H' ν) :
    Set.EqOn H H' (normalizedStrip n l) := by
  have hpos : ∀ p ∈ permutationInversions r w, p.1 < p.2 :=
    fun p hp => ((mem_permutationInversions_iff r w p).mp hp).1
  have hdense : Dense {ν | normalizationRegular n Λ Λ' w ν} :=
    dense_regular n (permutationInversions r w) hpos Λ Λ'
      (fun p hp => ⟨(hΛ _ _ (hpos p hp)).1, (hΛ _ _ (hpos p hp)).not_eventually_eq_zero⟩)
      (fun p hp => ⟨(hΛ' _ _ (hpos p hp)).1, (hΛ' _ _ (hpos p hp)).not_eventually_eq_zero⟩)
  obtain ⟨x, hx, hxdom⟩ :=
    hdense.inter_nhds_nonempty (eventually_dominant (dominant_basePoint l))
  have hxreg : ∀ᶠ ν in 𝓝 x, normalizationRegular n Λ Λ' w ν := by
    refine (Filter.eventually_all_finset _).2 fun p hp => ?_
    obtain ⟨han, han', hne⟩ := hx p hp
    have hplus : Continuous (fun ν : V => (1 : ℂ) + n * (ν p.1 - ν p.2)) := by fun_prop
    have hminus : Continuous (fun ν : V => (1 : ℂ) - n * (ν p.1 - ν p.2)) := by fun_prop
    have hcont : ContinuousAt (fun ν : V => Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) x :=
      han'.continuousAt.comp' (f := fun ν : V => 1 - n * (ν p.1 - ν p.2)) hminus.continuousAt
    filter_upwards [(hplus.tendsto x).eventually han.eventually_analyticAt,
      (hminus.tendsto x).eventually han'.eventually_analyticAt, hcont.eventually_ne hne]
      with ν hν hν' hnν
    exact ⟨hν, hν', hnν⟩
  have han := Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn
    (isOpen_strip n l) (hH.sub hH')
  have hz : Set.EqOn (fun ν => H ν - H' ν) 0 (normalizedStrip n l) :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_strip n l).isPreconnected
      (mem_strip_of_dominant n hxdom) (by
        filter_upwards [eventually_dominant hxdom, hxreg] with ν hdom hreg
        exact sub_eq_zero.mpr (heq ν hdom hreg))
  exact fun ν hν => sub_eq_zero.mp (hz hν)

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem exists_root_normalizers {ω : kpPowerCenterPreimage D c →* ℂˣ}
    (hroot : ∀ i j : Fin r, i < j → ∃ χ : HeckeCharacter K,
      IsKPRootPowerHeckeCharacter D c ω i j χ) :
    ∃ (χ : Fin r → Fin r → HeckeCharacter K) (Λ Λ' : Fin r → Fin r → ℂ → ℂ),
      (∀ i j, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) ∧
      (∀ i j, i < j → (χ i j).IsCompletedLFunction (Λ i j)) ∧
      (∀ i j, i < j → (χ i j)⁻¹.IsCompletedLFunction (Λ' i j)) := by
  have h : ∀ i j : Fin r, ∃ χ : HeckeCharacter K,
      i < j → IsKPRootPowerHeckeCharacter D c ω i j χ := by
    intro i j
    by_cases hij : i < j
    · obtain ⟨χ, hχ⟩ := hroot i j hij
      exact ⟨χ, fun _ => hχ⟩
    · exact ⟨1, fun h => (hij h).elim⟩
  choose χ hχ using h
  choose Λ hΛ using fun i j => HeckeCharacter.exists_isCompletedLFunction (χ i j)
  choose Λ' hΛ' using fun i j => HeckeCharacter.exists_isCompletedLFunction (χ i j)⁻¹
  exact ⟨χ, Λ, Λ', hχ, fun i j _ => hΛ i j, fun i j _ => hΛ' i j⟩

variable {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}

/-- Two normalized families for the same measure agree on the strip on any flat family whose
positive root Hecke characters exist. -/
theorem IsKPNormalizedIntertwiningFamily.eq_flatValue
    {μ : @Measure (Adeles K) (borel (Adeles K))}
    {N N' : Weyl → (E → ℂ) → E → ℂ}
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    (hN' : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N')
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hroot : ∀ i j : Fin r, i < j → ∃ χ : HeckeCharacter K,
      IsKPRootPowerHeckeCharacter D c ω i j χ)
    (w : Weyl) {f : E → ℂ} (hf : f ∈ S ω) {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F)
    {ν : V} (hν : ν ∈ normalizedStrip n l) :
    N w (F ν) = N' w (F ν) := by
  obtain ⟨χ, Λ, Λ', hχ, hΛ, hΛ'⟩ := exists_root_normalizers hroot
  funext g
  obtain ⟨hd, hI⟩ := hN ω l hω hl χ hχ Λ Λ' hΛ hΛ' w f hf F hF g
  obtain ⟨hd', hI'⟩ := hN' ω l hω hl χ hχ Λ Λ' hΛ hΛ' w f hf F hF g
  refine eqOn_strip_of_eq_on_dominant_regular hΛ hΛ' w hd hd' ?_ hν
  intro y hyd hyr
  have hr p (hp : p ∈ permutationInversions r w) := And.intro (hyr p hp).1 (hyr p hp).2.1
  have hne : (∏ p ∈ permutationInversions r w, Λ' p.1 p.2 (1 - n * (y p.1 - y p.2))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hyr p hp).2.2
  exact mul_left_cancel₀ hne ((hI y hyd hr).symm.trans (hI' y hyd hr))

/-- The identity permutation acts as the identity on the strip of a flat family whose
positive root Hecke characters exist. -/
theorem IsKPNormalizedIntertwiningFamily.one_flatValue
    {μ : @Measure (Adeles K) (borel (Adeles K))}
    {N : Weyl → (E → ℂ) → E → ℂ}
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hroot : ∀ i j : Fin r, i < j → ∃ χ : HeckeCharacter K,
      IsKPRootPowerHeckeCharacter D c ω i j χ)
    {f : E → ℂ} (hf : f ∈ S ω) {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F)
    {ν : V} (hν : ν ∈ normalizedStrip n l) :
    N 1 (F ν) = F ν := by
  obtain ⟨χ, Λ, Λ', hχ, hΛ, hΛ'⟩ := exists_root_normalizers hroot
  funext g
  let _ := D.adelicTopology
  obtain ⟨hd, hI⟩ := hN ω l hω hl χ hχ Λ Λ' hΛ hΛ' 1 f hf F hF g
  refine eqOn_strip_of_eq_on_dominant_regular hΛ hΛ' 1 hd
    (hF.differentiable g).differentiableOn ?_ hν
  intro y hyd hyr
  have h := hI y hyd (fun p hp => ⟨(hyr p hp).1, (hyr p hp).2.1⟩)
  have hroots : Finset.univ.filter
      (fun p : Fin r × Fin r => p.1 < p.2 ∧ (1 : Weyl) p.2 < (1 : Weyl) p.1) = ∅ :=
    permutationInversions_id_eq_empty r
  simpa only [hroots, Finset.prod_empty, one_mul, borelIntertwiningIntegral_one] using h.symm

/-- On the normalization strip, the identity permutation fixes a flat value and every
normalized family for the same measure acts on that value in the same way. -/
def KPNormalizedFlatValueLaws (μ : @Measure (Adeles K) (borel (Adeles K)))
    (N : Weyl → (E → ℂ) → E → ℂ) (l : Fin r → ℝ) (F : V → E → ℂ) : Prop :=
  ∀ ν ∈ normalizedStrip n l, N 1 (F ν) = F ν ∧
    ∀ N' : Weyl → (E → ℂ) → E → ℂ,
      IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N' →
        ∀ w : Weyl, N w (F ν) = N' w (F ν)

/-- Every normalized family satisfies the two flat-value laws when the positive root
Hecke characters exist. -/
theorem IsKPNormalizedIntertwiningFamily.flatValueLaws
    {μ : @Measure (Adeles K) (borel (Adeles K))} {N : Weyl → (E → ℂ) → E → ℂ}
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hroot : ∀ i j : Fin r, i < j → ∃ χ : HeckeCharacter K,
      IsKPRootPowerHeckeCharacter D c ω i j χ)
    {f : E → ℂ} (hf : f ∈ S ω) {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F) :
    KPNormalizedFlatValueLaws (c := c) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ)
      (ε := ε) μ N l F := by
  intro ν hν
  exact ⟨hN.one_flatValue hω hl hroot hf hF hν,
    fun _ hN' w => hN.eq_flatValue hN' hω hl hroot w hf hF hν⟩

end Langlands.KazhdanPatterson
