import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerKFiniteScalar
import Langlands.Covering.KazhdanPatterson.KPExceptionalStarFactorizationProof
import Langlands.Analysis.SeveralComplex.ParametricIntegral
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatDerivativeContinuity
import Langlands.Covering.KazhdanPatterson.KPSectionAverageNormalizedIntertwining

/-! # Detecting a nonzero normalized value through a star average -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson
namespace LongKFinite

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

/-- Parameter strip for holomorphic normalized flat sections. -/
abbrev strip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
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

open scoped commutatorElement
local notation "R" => Finset.univ.filter (fun ij : Fin r × Fin r => Prod.fst ij < Prod.snd ij)
local notation "w₀" => (Fin.revPerm : W)

/-- The positive chamber lies inside the holomorphy strip. -/
theorem chamber_subset (n : ℕ) {r : ℕ} (l : Fin r → ℝ) :
    kpExceptionalIntertwiningChamber l ⊆ strip n l := by
  intro ν hν i j hij
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
    (sub_nonpos.mpr (hν hij).le)) zero_lt_one

set_option maxHeartbeats 1500000 in
include hN hμ hω hl in
/-- A nonzero value of the continued star coefficient forces a nonzero value of the
normalized family on the smooth section inducing that coefficient. -/
theorem ne_zero_of_average
  (hroot : ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ), IsKPEisensteinCharacter D c σ ε ω →
    ∀ i j : Fin r, i ≠ j → ∃ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω i j χ)
  (hcomm : ∀ i j : Fin r, i ≠ j → ∀ (x y : D.cocycle.Extension) (t u : Ideles K),
    kpNumberFieldAdelicProjection D x = kpCorootMatrix i j t →
    kpNumberFieldAdelicProjection D y = kpCorootMatrix i j u →
    ⁅x, y⁆ ^ (n * (n - 1) / 2) = 1)
  (hla : StrictAnti l) (hχp : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
  (hΛp : ∀ i j, i < j → (χ i j).IsCompletedLFunction (Λ i j))
  {f : E → ℂ} (hf : f ∈ Γ ω)
  (hw : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w₀)) ω ω')
  (H : ∀ v, Subgroup (D.localCocycle v).Extension) (hH : IsKPLocalMaximalAbelianFamily D H)
  (hc : Z ≤ Hs H) (hT : Hs H ≤ T) (ξ : Hs H →* ℂˣ)
  (hξ : IsKPStarCharacter D c σ (Hs H) hc ω' ξ)
  [CompactSpace (Q H)] (m : Measure (Q H)) [IsFiniteMeasure m] (g : E)
  (F : V → ℂ) (hF : DifferentiableOn ℂ F (kpExceptionalIntertwiningChamber l)) (hne : F 0 ≠ 0)
  (B : ℝ) (hcomp : ∀ ν ∈ kpLongIntertwiningComparisonSet l n B,
    (∏ ij ∈ R, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) ≠ 0 ∧
    (∏ ij ∈ R, Λ ij.1 ij.2 (1 + n * (ν ij.1 - ν ij.2))) *
      avg[H, hT, ξ, m] (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w₀
        (flatBorelFamily p f ν) ν) g =
    (∏ ij ∈ R, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) * F ν) :
  N w₀ (flatBorelFamily p f 0) ≠ 0 := by
  obtain ⟨η, L, hη, hi, hL⟩ := exists_kpIntertwiningNormalizationFactors hA (hroot ω hω) hcomm
  let φ := kpNormalizedFlatSection D N w₀ (flatBorelFamily p f)
  have hsec : ∀ z ∈ strip n l, φ z ∈ Γ ω' := fun _ hz =>
    hN.kpNormalizedFlatSection_mem_sections hμ hω hl hη hi hL hroot hcomm w₀ hw hf
      (isFlatBorelFamily_flatBorelFamily p f) hz
  obtain ⟨q, O, hq, -, ho, ⟨ν₀, hν₀⟩, hsub, heq⟩ := comparison hN hω hl hχp hΛp
    (isOpen_kpLongIntertwiningComparisonSet l n B)
    (nonempty_kpLongIntertwiningComparisonSet hla n B) inter_subset_left
  let Aφ (z : V) := avg[H, hT, ξ, m] (φ z) g
  have hd : DifferentiableOn ℂ (fun z => q z * Aφ z) (kpExceptionalIntertwiningChamber l) :=
    hq.differentiableOn.mul ((differentiableOn_averaged_normalized_section hN hμ hω hl hη hi hL
      w₀ hf hsec H hH hc hT ξ hξ m g).mono (chamber_subset n l))
  have he : F =ᶠ[𝓝 ν₀] (fun z => q z * Aφ z) := by
    filter_upwards [ho.mem_nhds hν₀] with z hz
    obtain ⟨hnz, he⟩ := hcomp z (hsub hz)
    apply mul_left_cancel₀ hnz
    rw [← he]
    unfold Aφ kpSectionAverage
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [kpSectionAverageIntegrand]
    rw [mul_left_comm, heq z hz f hf]
    unfold φ
    ring
  have hopen := isOpen_kpExceptionalIntertwiningChamber l
  have hzero : (0 : V) ∈ kpExceptionalIntertwiningChamber l := by
    simpa [kpExceptionalIntertwiningChamber] using hla
  have h0 := (analyticOnNhd_of_differentiableOn hopen hF).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_of_differentiableOn hopen hd) (convex_kpExceptionalIntertwiningChamber l).isPreconnected
    (kpEisensteinConvergenceSet_subset_kpExceptionalIntertwiningChamber l (hsub hν₀).1) he hzero
  intro hvan
  apply hne
  rw [h0]
  unfold Aφ φ kpNormalizedFlatSection
  simp only [hvan]
  simp [kpSectionAverage, kpSectionAverageIntegrand, flatBorelFamily]

end LongKFinite
end Langlands.KazhdanPatterson
