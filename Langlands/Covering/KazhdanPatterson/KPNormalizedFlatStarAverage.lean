import Langlands.Analysis.SeveralComplex.ParametricIntegral
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatDerivativeContinuity
import Langlands.Covering.KazhdanPatterson.KPSectionAverageNormalizedIntertwining

/-! # Continuation of the Weyl transport of a star average -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory NumberField Set TopologicalSpace _root_.Topology
open Langlands.Analysis.SeveralComplex Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.ArchimedeanGL
open NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

private theorem continuous_of_compact_right {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [WeaklyLocallyCompactSpace Y]
    [TopologicalSpace Z] {F : X × Y → Z}
    (hF : ∀ C : Compacts Y, Continuous (fun q : X × C => F (q.1, q.2))) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨C, hCc, hCq⟩ := exists_compact_mem_nhds q.2
  have hcont : ContinuousOn F (univ ×ˢ C) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let lift (x : (univ ×ˢ C : Set (X × Y))) : X × (⟨C, hCc⟩ : Compacts Y) :=
      (x.1.1, ⟨x.1.2, x.2.2⟩)
    have hlift : Continuous lift :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun x => x.2.2)
    exact ((hF ⟨C, hCc⟩).comp hlift).congr fun x => by
      change F (x.1.1, x.1.2) = F x.1
      rw [Prod.eta]
  have hnear : univ ×ˢ C ∈ 𝓝 q :=
    mem_nhds_prod_iff.mpr ⟨univ, univ_mem, C, hCq, Subset.rfl⟩
  exact (hcont q (mem_of_mem_nhds hnear)).continuousAt hnear

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ} {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {ω ω' : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Z" => kpPowerCenterPreimage D c
local notation "T" => kpAdelicTorusPreimage D
local notation "S₀" => kpRationalPowerCenterSubgroup D c σ
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "W" => Equiv.Perm (Fin r)
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "Hs" H:arg => kpAdelicLocalProduct D H
local notation "Q" H:arg => kpStarQuotient D c σ H
local notation "hB[" h "]" => le_trans h (kpAdelicTorusPreimage_le_borelPreimage D)
local notation "avg[" H "," h "," χ "," m "]" => kpSectionAverage p (Hs H) S₀ hB[h] χ m

private local instance : TopologicalSpace E := D.adelicTopology
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance (L : Subgroup E) : MeasurableSpace (L ⧸ (S₀).subgroupOf L) := borel _
private local instance (L : Subgroup E) : BorelSpace (L ⧸ (S₀).subgroupOf L) := ⟨rfl⟩

private abbrev strip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

set_option maxHeartbeats 850000 in
include hN hμ hω hl hχ hχinv hΛ in
private theorem continuous_untwisted_on_compact_parameter (w : W) {f : E → ℂ}
    (hf : f ∈ Γ ω) (B : Compacts V) (hBstrip : (B : Set V) ⊆ strip n l)
    (hsec : ∀ z ∈ strip n l, kpNormalizedFlatSection D N w (flatBorelFamily p f) z ∈ Γ ω') :
    Continuous (fun q : B × E => kpNormalizedFlatSection D N w (flatBorelFamily p f) q.1 q.2) := by
  have := D.adelic_isTopologicalGroup hOpen
  let hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  let : WeaklyLocallyCompactSpace E := weaklyLocallyCompactSpace_of_isLocalHomeomorph hp
  let φ (z : B) := kpNormalizedFlatSection D N w (flatBorelFamily p f) (z : V)
  have hφ (z : B) : φ z ∈ Γ ω' := hsec z (hBstrip z.2)
  have hC (C : Compacts E) : Continuous (fun q : B × C => φ q.1 q.2) := by
    let d (z : B) := compactEnvelopingCoordinate hp (hφ z).1.2.1 (hφ z).1.2.2.1 1 C
    have hd : Continuous d :=
      hN.continuous_kpNormalizedFlatDerivative hμ hω hl hχ hχinv hΛ w hf B hBstrip hφ 1 C
    refine (continuous_eval.comp ((hd.comp continuous_fst).prodMk continuous_snd)).congr ?_
    intro q
    change envelopingDerivative p 1 (φ q.1) q.2 = φ q.1 q.2
    obtain ⟨ψ, hψ⟩ := (hφ q.1).1.2.1 (q.2 : E)
    rw [envelopingDerivative_eq_of_slice hp.isOpenMap 1 hψ, ArchimedeanGL.envelopingAction_one]
    have hone := (mem_of_mem_nhds hψ) (1 : InfiniteAdelicGL K r) (by rw [map_one, map_one])
    simpa only [mul_one] using hone.symm
  exact continuous_of_compact_right hC

set_option maxHeartbeats 1000000 in
include hN hμ hω hl hχ hχinv hΛ in
private theorem differentiableOn_averaged_normalized_section (w : W) {f : E → ℂ}
    (hf : f ∈ Γ ω)
    (hsec : ∀ z ∈ strip n l, kpNormalizedFlatSection D N w (flatBorelFamily p f) z ∈ Γ ω')
    (H : ∀ v, Subgroup (D.localCocycle v).Extension) (hH : IsKPLocalMaximalAbelianFamily D H)
    (hc : Z ≤ Hs H) (hT : Hs H ≤ T) (ξ : Hs H →* ℂˣ)
    (hξ : IsKPStarCharacter D c σ (Hs H) hc ω' ξ)
    [CompactSpace (Q H)] (m : Measure (Q H)) [IsFiniteMeasure m] (g : E) :
    DifferentiableOn ℂ (fun z =>
      avg[H, hT, ξ, m] (kpNormalizedFlatSection D N w (flatBorelFamily p f) z) g) (strip n l) := by
  have := D.adelic_isTopologicalGroup hOpen
  let φ (z : V) := kpNormalizedFlatSection D N w (flatBorelFamily p f) z
  have hw : Differentiable ℂ (kpWeylParameter w : V → V) :=
    differentiable_pi.2 fun i => differentiable_apply (w⁻¹ i)
  have hφ (x : E) : DifferentiableOn ℂ (fun z => φ z x) (strip n l) := by
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p x)
    have hh := (differentiable_borelHeightCharacter t).comp hw.neg
    refine (hh.differentiableOn.mul (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w hf
      (isFlatBorelFamily_flatBorelFamily p f) x)).congr fun z _ => ?_
    exact isFlatBorelFamily_flatBorelFamily p (N w (flatBorelFamily p f z)) _ x t ht
  let J (z : V) := kpSectionAverageIntegrand p (Hs H) S₀ hB[hT] ξ (φ z) g
  have hJ (B : Compacts V) (hBstrip : (B : Set V) ⊆ strip n l) :
      Continuous (fun q : B × (Q H) => J q.1 q.2) := by
    let mk : Hs H → Q H := QuotientGroup.mk
    have hq : IsQuotientMap (Prod.map (id : B → B) mk) :=
      (IsOpenQuotientMap.id.prodMap (QuotientGroup.isOpenQuotientMap_mk (N := (S₀).subgroupOf (Hs H)))).isQuotientMap
    rw [hq.continuous_iff]
    have hcφ := continuous_untwisted_on_compact_parameter hN hμ hω hl hχ hχinv hΛ
      w hf B hBstrip hsec
    have hfactor := continuous_kpSectionFactor p (Hs H) hB[hT] hξ.1
      (continuous_borelHalfModulus_of_le_borelTorusPreimage
        (kpNumberFieldAdelicProjection_continuous D hOpen hπ) hT hB[hT])
    have hright : Continuous (fun q : B × (Hs H) => (q.2 : E) * g) :=
      (continuous_subtype_val.comp continuous_snd).mul (continuous_const (y := g))
    refine (((hfactor.inv₀ (kpSectionFactor_ne_zero p (Hs H) hB[hT] ξ)).comp continuous_snd).mul
      (hcφ.comp (continuous_fst.prodMk hright))).congr ?_
    intro q
    exact (kpSectionAverageIntegrand_mk (kpAdelicLocalProduct_mul_comm D H hH.2.1)
      (kpEisensteinSections_mul_of_mem_star D c σ hσ hOpen hπ hA ω' (Hs H) hc hB[hT] ξ
        hξ (hsec q.1 (hBstrip q.1.2))) q.2 g).symm
  change DifferentiableOn ℂ (fun z => ∫ q, J z q ∂m) (strip n l)
  refine differentiableOn_integral_of_bounded m J (isOpen_strip n l) ?_ ?_ ?_
  · intro q
    let a := kpCosetRepresentative (Hs H) S₀ q
    change DifferentiableOn ℂ
      (fun z => (kpSectionFactor p (Hs H) hB[hT] ξ a)⁻¹ * φ z (a * g)) (strip n l)
    exact (hφ (a * g)).const_mul _
  · intro z hz
    let B : Compacts V := ⟨{z}, isCompact_singleton⟩
    let t : B := ⟨z, mem_singleton _⟩
    exact ((hJ B (singleton_subset_iff.mpr hz)).comp
      ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable
  · intro B hBstrip hBc
    obtain ⟨M, hM⟩ := (isCompact_range (hJ ⟨B, hBc⟩ hBstrip).norm).bddAbove
    exact ⟨M, fun z hz q => hM (mem_range_self ((⟨z, hz⟩ : (⟨B, hBc⟩ : Compacts V)), q))⟩

include hOpen hπ hA hσ in
/-- A holomorphic normalization of the standard integral of a star average
is the conjugate star average of the normalized flat value, with its height restored. -/
def KPNormalizedFlatStarAverageStatement : Prop :=
  have := ‹Finite A›;
  KPFactorizableSectionsProperties D c hOpen hπ hA σ hσ ε →
  ∀ (w : W) (H H' : ∀ v, Subgroup (D.localCocycle v).Extension),
    IsKPLocalMaximalAbelianFamily D H → IsKPLocalMaximalAbelianFamily D H' →
    Hs H' = (Hs H).map (MulAut.conj (σ (GroupScheme.GeneralLinear.permGL K w))).toMonoidHom →
    ∀ (hc : Z ≤ Hs H) (hc' : Z ≤ Hs H') (hT : Hs H ≤ T) (hT' : Hs H' ≤ T)
      (ξ : Hs H →* ℂˣ) (ξ' : Hs H' →* ℂˣ),
      IsKPStarCharacter D c σ (Hs H) hc ω ξ → IsKPStarCharacter D c σ (Hs H') hc' ω' ξ' →
      (∀ (h : Hs H) (h' : Hs H'),
        (h' : E) = σ (GroupScheme.GeneralLinear.permGL K w) * h *
          (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ → ξ' h' = ξ h) →
      ∀ (m : Measure (Q H)) (m' : Measure (Q H')),
        IsProbabilityMeasure m → IsProbabilityMeasure m' →
        SMulInvariantMeasure (Hs H) (Q H) m → SMulInvariantMeasure (Hs H') (Q H') m' →
        CompactSpace (Q H') →
      ∀ f ∈ Γ ω,
        (∀ z ∈ strip n l, kpNormalizedFlatSection D N w (flatBorelFamily p f) z ∈ Γ ω') →
      ∀ (g : E) (F : V → ℂ), DifferentiableOn ℂ F (strip n l) →
        (∀ z ∈ kpEisensteinConvergenceSet l, IsKPIntertwiningNormalizationRegular n Λ z →
          F z = kpIntertwiningNormalizationFactor n Λ w z *
            borelIntertwiningIntegral U μ w (flatBorelFamily p (avg[H, hT, ξ, m] f) z) g) →
      ∀ z ∈ strip n l,
        F z = flatBorelFamily p (avg[H', hT', ξ', m']
          (kpNormalizedFlatSection D N w (flatBorelFamily p f) z)) (kpWeylParameter w z) g

set_option maxHeartbeats 1400000 in
include hN hμ hω hl hχ hχinv hΛ in
/-- Continue the dominant-chamber equality of the normalized integral of a star
average and the conjugate star average of the normalized section to the whole strip. -/
theorem IsKPNormalizedIntertwiningFamily.flatValue_kpSectionAverage_weyl :
    KPNormalizedFlatStarAverageStatement (D := D) (c := c) (hOpen := hOpen) (hπ := hπ)
      (hA := hA) (hσ := hσ) (ε := ε) (μ := μ) (N := N) (ω := ω) (ω' := ω') (l := l) (Λ := Λ) := by
  intro hFact w H H' hH hH' hconj hc hc' hT hT' ξ ξ' hξ hξ' htransport
    m m' hm hm' hmInv hm'Inv hcompact f hf hsec g F hF hmatch
  have := D.adelic_isTopologicalGroup hOpen
  let φ (z : V) := kpNormalizedFlatSection D N w (flatBorelFamily p f) z
  let L (z : V) := flatBorelFamily p (avg[H', hT', ξ', m'] (φ z)) (kpWeylParameter w z) g
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  have hw : Differentiable ℂ (kpWeylParameter w : V → V) :=
    differentiable_pi.2 fun i => differentiable_apply (w⁻¹ i)
  have hL : DifferentiableOn ℂ L (strip n l) := by
    refine (((differentiable_borelHeightCharacter t).comp hw).differentiableOn.mul
      (differentiableOn_averaged_normalized_section hN hμ hω hl hχ hχinv hΛ
        w hf hsec H' hH' hc' hT' ξ' hξ' m' g)).congr fun z _ => ?_
    exact isFlatBorelFamily_flatBorelFamily p (avg[H', hT', ξ', m'] (φ z)) _ g t ht
  have heq (z : V) (hz : z ∈ kpEisensteinConvergenceSet l)
      (hreg : IsKPIntertwiningNormalizationRegular n Λ z) : F z = L z := by
    let M := kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (flatBorelFamily p f z) z
    let κ := kpIntertwiningNormalizationFactor n Λ w z
    have hφM : φ z = fun x => κ * M x := by
      funext x
      obtain ⟨s, hs⟩ := exists_isBorelIwasawaDiagonal (p x)
      have hn := hN.eq_factor_mul_integral hω hl hχ hχinv hΛ w hf
        (isFlatBorelFamily_flatBorelFamily p f) hz hreg x
      change flatBorelFamily p (N w (flatBorelFamily p f z)) (-kpWeylParameter w z) x = _
      have hheight : N w (flatBorelFamily p f z) x =
          borelHeightCharacter (kpWeylParameter w z) s * φ z x :=
        eq_borelHeightCharacter_mul_flatBorelFamily_neg
          (N w (flatBorelFamily p f z)) (kpWeylParameter w z) hs
      have hint := borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ
        μ w (flatBorelFamily p f z) z hs
      change borelIntertwiningIntegral U μ w (flatBorelFamily p f z) x =
        borelHeightCharacter (kpWeylParameter w z) s * M x at hint
      rw [hheight, hint, mul_left_comm] at hn
      exact mul_left_cancel₀ (borelHeightCharacter_ne_zero _ _) hn
    have havg : avg[H', hT', ξ', m'] (φ z) g = κ * avg[H', hT', ξ', m'] M g := by
      rw [hφM, kpSectionAverage, kpSectionAverage, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [kpSectionAverageIntegrand, mul_left_comm]
    have hinter := kpSectionAverageNormalizedIntertwining D c hOpen hπ hA σ hσ ε
      hFact ω l hω hl H hH hc hT ξ hξ m hm hmInv μ hμ w (Hs H') hconj hT' ξ' htransport
      m' hm' hm'Inv f hf z hz g
    change borelIntertwiningIntegral U μ w (flatBorelFamily p (avg[H, hT, ξ, m] f) z) g =
      borelIwasawaHeightCharacter (kpWeylParameter w z) (p g) * avg[H', hT', ξ', m'] M g at hinter
    change F z = flatBorelFamily p (avg[H', hT', ξ', m'] (φ z)) (kpWeylParameter w z) g
    rw [hmatch z hz hreg, hinter, flatBorelFamily_eq_borelIwasawaHeightCharacter, havg]
    ring
  obtain ⟨z₀, hreg, hdom⟩ := (dense_kpIntertwiningNormalizationRegular n hΛ).inter_nhds_nonempty
    (eventually_dominant (dominant_basePoint l))
  have hevent : F =ᶠ[𝓝 z₀] L := by
    filter_upwards [eventually_dominant hdom,
      (isOpen_kpIntertwiningNormalizationRegular n Λ).mem_nhds hreg] with z hz hzr
    exact heq z hz hzr
  exact (analyticOnNhd_of_differentiableOn (isOpen_strip n l) hF).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_of_differentiableOn (isOpen_strip n l) hL) (convex_strip n l).isPreconnected
    (mem_strip_of_dominant n hdom) hevent

end Langlands.KazhdanPatterson
