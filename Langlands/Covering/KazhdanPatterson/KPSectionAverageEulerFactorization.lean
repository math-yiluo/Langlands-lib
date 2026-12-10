import Langlands.Covering.KazhdanPatterson.KPFactorizableSectionsProof
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalEulerTail
import Langlands.Covering.KazhdanPatterson.KPSectionAverageFlatIntertwining
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods

/-! # Euler product factorization for the flat section average -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Function _root_.MeasureTheory NumberField IsDedekindDomain KTheory
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicCoordinateExhaustion
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

section Levels

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => D.cocycle.Extension

private theorem localEmbedding_mem_levelAway (S : Finset V) {q : V} (hq : q ∉ S)
    {z : (D.localCocycle q).Extension} (hz : z ∈ D.liftedLevel q) :
    D.localEmbedding q z ∈ D.liftedLevelAway (S : Set V) := by
  refine D.mem_liftedLevelAway_iff.mpr
    ⟨RestrictedProduct.mulSingle D.liftedLevel q z, ?_, ?_, rfl⟩
  · intro j
    by_cases hj : j = q
    · subst j
      rwa [RestrictedProduct.mulSingle_eq_same]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hj]
      exact one_mem _
  · intro j hj
    exact RestrictedProduct.mulSingle_eq_of_ne _ _ (fun h : j = q => hq (h ▸ hj))

variable [∀ q, TopologicalSpace (D.localCocycle q).Extension]

private local instance : TopologicalSpace E := D.adelicTopology

/-- A continuous character on an adelic subgroup is trivial on its intersection with
the product of the lifted levels away from a sufficiently large finite set. -/
theorem exists_finset_character_eq_one_on_liftedLevelAway {H : Subgroup E}
    (χ : H →* ℂˣ) (hχ : Continuous χ) :
    ∃ S : Finset V, ∀ h : H, (h : E) ∈ D.liftedLevelAway (S : Set V) → χ h = 1 := by
  let F : H → ℂ := fun h => χ h
  have hF : Continuous F := Units.continuous_val.comp hχ
  have hF1 : F 1 = 1 := by simp [F]
  have hsmall : F ⁻¹' Metric.ball (1 : ℂ) (1 / 2) ∈ nhds (1 : H) := by
    apply hF.continuousAt.preimage_mem_nhds
    rw [hF1]
    exact Metric.ball_mem_nhds _ (by norm_num)
  obtain ⟨W, hW, hsub⟩ := (mem_nhds_subtype (H : Set E) (1 : H) _).mp hsmall
  obtain ⟨S, hS⟩ := D.exists_finset_liftedLevelAway_subset_of_mem_nhds_one hW
  refine ⟨S, fun h hh => Units.ext ?_⟩
  rw [Units.val_one]
  refine complex_eq_one_of_forall_norm_pow_sub_one_le (ε := 1 / 2) (by norm_num) fun k => ?_
  have hk : (h ^ k : H) ∈ F ⁻¹' Metric.ball (1 : ℂ) (1 / 2) :=
    hsub (hS (show (h : E) ^ k ∈ D.liftedLevelAway (S : Set V) from pow_mem hh k))
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hk
  simpa only [F, map_pow, Units.val_pow_eq_pow_val] using hk.le

variable [NeZero n]

private theorem exists_intertwining_places
    (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
    (H : ∀ q, Subgroup (D.localCocycle q).Extension) (hH : IsKPLocalMaximalAbelianFamily D H)
    (χ : kpAdelicLocalProduct D H →* ℂˣ) (hχ : Continuous χ)
    {f : E → ℂ} (hf : HasFiniteLevel (kpNumberFieldAdelicProjection D) f)
    (S₀ : Finset V) (a x : D.RestrictedLocalCovers) :
    ∃ S : Finset V, S₀ ⊆ S ∧
      (∀ q ∉ S, q ∈ kpNumberFieldTamePlaces n ∧
        IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension) ∧
        D.liftedLevel q ⊓ kpLocalTorusPreimage D q ≤ H q ∧
        ∀ z ∈ D.liftedLevel q ⊓ H q, ∀ h : kpAdelicLocalProduct D H,
          (h : E) = D.localEmbedding q z → χ h = 1) ∧
      (∀ q ∉ S, ∀ k ∈ D.liftedLevel q, ∀ g, f (g * D.localEmbedding q k) = f g) ∧
      (∀ q ∉ S, a q ∈ D.liftedLevel q) ∧ (∀ q ∉ S, x q ∈ D.liftedLevel q) := by
  obtain ⟨Sχ, hSχ⟩ := exists_finset_character_eq_one_on_liftedLevelAway D χ hχ
  obtain ⟨Sf, hSf⟩ := D.exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel hf
  let good (q : V) := q ∈ kpNumberFieldTamePlaces n ∧
    IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension) ∧
    D.liftedLevel q ⊓ kpLocalTorusPreimage D q ≤ H q ∧
    a q ∈ D.liftedLevel q ∧ x q ∈ D.liftedLevel q
  have hgood : ∀ᶠ q in cofinite, good q := (eventually_kpNumberFieldTamePlaces n).and
    (hOpen.and (hH.2.2.2.and (a.property.and x.property)))
  let bad := (eventually_cofinite.mp hgood).toFinset
  let S := S₀ ∪ (Sχ ∪ (Sf ∪ bad))
  have hqgood (q : V) (hq : q ∉ S) : good q := by
    by_contra hn
    have hbad : q ∈ bad := (eventually_cofinite.mp hgood).mem_toFinset.mpr hn
    exact hq (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hbad)))
  refine ⟨S, Finset.subset_union_left, ?_, ?_, fun q hq => (hqgood q hq).2.2.2.1,
    fun q hq => (hqgood q hq).2.2.2.2⟩
  · intro q hq
    obtain ⟨ht, ho, hl, -, -⟩ := hqgood q hq
    refine ⟨ht, ho, hl, fun z hz h he => hSχ h ?_⟩
    rw [he]
    exact localEmbedding_mem_levelAway D Sχ
      (fun hq' => hq (Finset.mem_union_right _ (Finset.mem_union_left _ hq'))) hz.1
  · intro q hq k hk
    exact hSf _ (localEmbedding_mem_levelAway D Sf
      (fun hq' => hq (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_left _ hq')))) hk)

end Levels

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

variable (H : ∀ q : KTheory.NumberFieldPlace K, Subgroup ((D₀).localCocycle q).Extension)
variable (hT : kpAdelicLocalProduct D₀ H ≤ kpAdelicTorusPreimage D₀)

local notation "Hs" => kpAdelicLocalProduct D₀ H
local notation "Q" => kpStarQuotient D₀ c σ H
local notation "hB" => hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)
local notation "rootHecke[" h "]" =>
  kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε _ h

private theorem invertedRoot_ne {w : W} (i : I(w)) : i.val.1 ≠ i.val.2 :=
  ((mem_permutationInversions_iff (m + 1) w i.val).mp i.property).1.ne

set_option maxHeartbeats 3000000 in
/-- In the right chamber, the flat intertwining integral of an averaged section
is a selected-place integral times a nonzero product of partial Hecke quotients.
The finite set of selected places can include any prescribed finite set. -/
def KPSectionAverageEulerFactorizationStatement : Prop :=
  letI := (D₀).adelicTopology
  letI : MeasurableSpace Q := borel _
  letI : MeasurableSpace (Adeles K) := borel _
  Function.Injective ε → 2 ≤ m + 1 → CompactSpace Q →
  IsKPLocalMaximalAbelianFamily D₀ H →
  ∀ (hcH : kpPowerCenterPreimage D₀ c ≤ Hs)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (χ : Hs →* ℂˣ) (l : Fin (m + 1) → ℝ),
    IsKPStarCharacter D₀ c σ Hs hcH ω χ →
    ∀ (hω : IsKPEisensteinCharacter D₀ c σ ε ω),
    IsKPEisensteinExponent D₀ c ω l →
    ∀ (μ : Measure Q), IsProbabilityMeasure μ → SMulInvariantMeasure Hs Q μ →
    ∀ (μA : Measure (Adeles K)), IsCovolumeOneAdeleHaar μA →
    ∀ w : W, ∃ B : ℝ, ∀ f ∈ Γ ω,
      ∀ (a x : (D₀).RestrictedLocalCovers),
      (D₀).coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ →
      ∀ S₀ : Finset V,
        let ψ := kpSectionAverage p Hs (kpRationalPowerCenterSubgroup D₀ c σ) hB χ μ f
        ∃ (S : Finset V), S₀ ⊆ S ∧
          (∀ q ∉ S, q ∈ kpNumberFieldTamePlaces n) ∧
          (∀ q ∉ S, a q ∈ (D₀).liftedLevel q) ∧ (∀ q ∉ S, x q ∈ (D₀).liftedLevel q) ∧
          (∃ (φ : (∀ q : S, ((D₀).localCocycle q.val).Extension) → ℂ)
            (Φ : ∀ q, ((D₀).localCocycle q).Extension → ℂ),
            (∀ q ∉ S, IsKPNormalizedSphericalVector D₀ hOpen hπ hA σ hσ H hB χ q (Φ q)) ∧
            ∀ z : (D₀).RestrictedLocalCovers,
              ψ ((D₀).coverMap z) = φ (fun q => z q.val) *
                ∏ᶠ q : {q // q ∉ S}, Φ q.val (z q.val)) ∧
          ∀ ν ∈ kpEisensteinConvergenceSet l,
            (∀ i ∈ I(w), B < (n * (ν i.1 - ν i.2)).re) →
            let R := ∏ i : I(w), kpPartialSphericalFactor (rootHecke[hω] (invertedRoot_ne i))
              (finitePlacesOf S) (n * (ν i.val.1 - ν i.val.2))
            R ≠ 0 ∧
            borelIntertwiningIntegral U μA w (flatBorelFamily p ψ ν) ((D₀).coverMap x) =
              R * ∫ y in integralOutside I(w⁻¹) (finitePlacesOf S),
                kpIntertwiningSelectedFactor D₀ hA S ψ ν w a x y
                  ∂(Measure.pi fun _ : I(w⁻¹) => μA)

set_option maxHeartbeats 2200000 in
theorem kpSectionAverageEulerFactorization :
    KPSectionAverageEulerFactorizationStatement hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε H hT := by
  let D := kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let := D.adelicTopology
  let : MeasurableSpace Q := borel _
  let : MeasurableSpace (Adeles K) := borel _
  let : ∀ q : Global.FinitePlace K, MeasurableSpace (placeCompletion K (Sum.inl q)) :=
    fun _ => borel _
  intro hε hr hcomp hH hcH ω χ l hχ hω hl μ hμ hμinv μA hμA w
  let := hμ
  have hfinite : IsFiniteMeasure μ := inferInstance
  have hfact := kpFactorizableSectionsStatement_holds K n hζ (m + 1) c hc ρ J hJ s hs
    hcoeff hTor hOpen hπ ε hε ω hω H hH hcH hT χ hχ μ hμ hμinv
  obtain ⟨B, htail⟩ := kpFinitePlaceSphericalEulerTail hζ c hc ρ hcoeff hJ s hs hOpen hπ σ hσ
    H hB ε ω χ l hε hr hcH hχ.2.1 hH hω hl w
  choose μq hμq using fun q : Global.FinitePlace K => exists_isKPPlaceHaar q
  refine ⟨B, ?_⟩
  intro f hf a x ha S₀ ψ
  obtain ⟨S, hS₀, hS, hright, haL, hxL⟩ :=
    exists_intertwining_places D₀ hOpen H hH χ hχ.1 hf.1.2.2.1 S₀ a x
  obtain ⟨φ, Φ, hΦ, hψ⟩ := hfact.2.2.2.2.2 S hS f hf hright
  have htame q hq := (hS q hq).1
  have hinf (t : NumberField.InfinitePlace K) : (Sum.inr t : V) ∈ S := by
    by_contra h
    exact htame _ h
  refine ⟨S, hS₀, htame, haL, hxL, ⟨φ, Φ, hΦ, hψ⟩, ?_⟩
  intro ν hν hgap R
  have hΦone (q : V) (hq : q ∉ S) (z : ((D₀).localCocycle q).Extension)
      (hz : z ∈ (D₀).liftedLevel q) : Φ q z = 1 := by
    simpa only [one_mul, (hΦ q hq).2.1] using (hΦ q hq).1 1 z hz
  obtain ⟨-, hprod, hR⟩ := htail S
    (fun q hq => ⟨htame q hq, (hS q hq).2.2⟩) Φ hΦ μq hμq ν hgap a x ha haL hxL
  have hint := kpSectionAverageFlatIntertwining D₀ c hOpen hπ hA σ hσ H hT ε
    hcomp hH hcH ω χ l hχ hω hl μ hfinite μA hμA f hf ν hν w ((D₀).coverMap x)
  exact ⟨hR, kpIntertwiningTailFactorization D₀ hA hOpen hπ σ hσ μA hμA.1 μq hμq
    S htame hinf ψ φ Φ hΦone hψ ν w a x ha haL hxL hint R hprod⟩

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
