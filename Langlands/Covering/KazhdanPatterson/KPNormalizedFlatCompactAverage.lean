import Langlands.Analysis.SeveralComplex.ParametricIntegral
import Langlands.Covering.CentralCoverCompactAverageSmooth
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSectionTransport
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatDerivativeContinuity
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatInversionComparison

/-! # Right compact averages of normalized flat sections -/

noncomputable section

open AlgebraicGeometry Filter MeasureTheory NumberField Set TopologicalSpace Topology
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Analysis.SeveralComplex Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.ArchimedeanGL Langlands.Global.PrimitiveAdelicHeight
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "G" => kpLinearScheme K r
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "W" => Equiv.Perm (Fin r)

private local instance : TopologicalSpace E := D.adelicTopology
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K

variable (B : Subgroup D.cocycle.Extension) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (m : Measure B) [IsFiniteMeasure m] (a : C(B, ℂ))
  (hB : ∀ k : B, kpNumberFieldAdelicProjection D k ∈ standardCompact K r)

local notation "avg" => coverRightCompactKernelAverage B m a

private abbrev sourceStrip (n : ℕ) (l : Fin r → ℝ) : Set V :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

omit [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  [CompactSpace B] [BorelSpace B] [IsFiniteMeasure m] in
include hB in
/-- The height twist commutes with averaging over a subgroup above the standard compact. -/
theorem flatBorelFamily_coverRightCompactKernelAverage (ν : V) (f : E → ℂ) :
    flatBorelFamily P (avg f) ν = avg (flatBorelFamily P f ν) := by
  funext g
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter]
  change borelIwasawaHeightCharacter ν (P g) * (∫ k : B, a k * f (g * k) ∂m) =
    ∫ k : B, a k * flatBorelFamily P f ν (g * k) ∂m
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have hk := congrFun (flatBorelFamily_comp_right_of_mem_standardCompact P ν f (hB k)) g
  change _ = a k * flatBorelFamily P f ν (g * k)
  rw [← hk, flatBorelFamily_eq_borelIwasawaHeightCharacter]
  change _ = a k * (borelIwasawaHeightCharacter ν (P g) * f (g * k))
  ring

variable [Finite A] {ω ω' : kpPowerCenterPreimage D c →* ℂˣ}

include hOpen hπ hA hσ in
/-- Right compact kernel averages preserve smooth Eisenstein sections. -/
theorem coverRightCompactKernelAverage_mem_kpEisensteinSections
    {d : ℕ} (hsmooth : SmoothOfRelativeDimension d (G).X.hom)
    (hcalc : AdelicDifferentialCommutator K G hsmooth) {f : E → ℂ} (hf : f ∈ S ω) :
    avg f ∈ S ω := by
  have := D.adelic_isTopologicalGroup hOpen
  have := hsmooth.smooth
  have hbridge (φ : E → ℂ) := isSmoothFunction_generalLinear_iff (kpCoverProjection D) φ
  simp only [generalLinearMatrixProjection_kpCoverProjection] at hbridge
  obtain ⟨⟨hc, hs, hl, hM, hU⟩, hT⟩ := Submodule.mem_inf.mp hf
  have hsm := isSmoothFunction_coverRightCompactKernelAverage
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ) B m hsmooth hcalc a
    ((hbridge f).mpr ⟨hc, hs, hl⟩)
  obtain ⟨hc', hs', hl'⟩ := (hbridge (avg f)).mp hsm
  apply Submodule.mem_inf.mpr
  refine ⟨⟨hc', hs', hl', fun x g => ?_, fun h x g => ?_⟩, fun t g => ?_⟩
  · exact coverRightCompactKernelAverage_mul_left B m a (hM x) g
  · simpa only [one_mul] using coverRightCompactKernelAverage_mul_left B m a
      (c := 1) (fun y => by rw [one_mul, hU h x y]) g
  · simpa only [one_mul] using coverRightCompactKernelAverage_mul_left B m a
      (c := 1) (fun y => by rw [one_mul, hT t y]) g

variable {μ : Measure (Adeles K)} (hμ : IsCovolumeOneAdeleHaar μ)

set_option maxHeartbeats 1000000 in
omit [Finite A] in
include hOpen hπ hA hσ hB hμ in
private theorem borelIntertwiningIntegral_coverRightCompactKernelAverage
    {w : W} {l : Fin r → ℝ} (hl : ∀ q ∈ permutationInversions r w, 1 < l q.1 - l q.2)
    {f : E → ℂ} (hf : Continuous f) (hbound : HasKPEisensteinSphericalBound D l f) (g : E) :
    borelIntertwiningIntegral U μ w (avg f) g = avg (borelIntertwiningIntegral U μ w f) g := by
  have := D.adelic_isTopologicalGroup hOpen
  have : μ.IsAddHaarMeasure := hμ.1
  let X := permutationInversions r w⁻¹ → Adeles K
  let μX := Measure.pi fun _ : permutationInversions r w⁻¹ => μ
  let e (Y : X) := (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
    borelUnipotentLift U (weylInversionMatrix w Y) * g
  have he : Continuous e :=
    (continuous_const.mul (continuous_borelUnipotentLift_weylInversionMatrix U w)).mul
      continuous_const
  let weight (x : E) := iwasawaWeight K r (fun i => l i + borelRho r i) (P x)
  have hweight (x : E) (k : B) : weight (x * k) = weight x := by
    simp only [weight, iwasawaWeight, map_mul,
      iwasawaNorm_mul_right K r _ _ (⟨P k, hB k⟩ : standardCompact K r)]
  have hint : Integrable (fun Y : X => weight (e Y)) μX := by
    refine (integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight_of_inversions
      μ hμ w l hl (P g)).norm.congr (ae_of_all _ fun Y => ?_)
    have hlinear : borelUnipotentLift (UnipotentLiftFamily.identity K r) (weylInversionMatrix w Y) =
        (borelMatrixUpperUnipotent (weylInversionMatrix w Y)).val :=
      map_borelUnipotentLift (UnipotentLiftFamily.identity K r) _
    simp only [weight, e, borelIntertwiningIntegrand, map_mul, map_inv, hσ,
      map_borelUnipotentLift, hlinear, kpEisensteinSphericalWeight, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (iwasawaWeight_pos K r _ _).le]
  obtain ⟨M, hM, hMf⟩ := hbound
  obtain ⟨L, hL⟩ := (isCompact_range a.continuous.norm).bddAbove
  let J (Y : X) (k : B) := a k * f (e Y * k)
  have hJ : Continuous (Function.uncurry J) :=
    (a.continuous.comp continuous_snd).mul
      (hf.comp ((he.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)))
  have hprod : Integrable (Function.uncurry J) (μX.prod m) := by
    refine ((hint.const_mul (max 0 L * M)).comp_fst m).mono' hJ.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have hk : ‖a z.2‖ ≤ max 0 L := (hL (mem_range_self z.2)).trans (le_max_right _ _)
    change ‖a z.2 * f (e z.1 * z.2)‖ ≤ max 0 L * M * weight (e z.1)
    rw [norm_mul, mul_assoc (max 0 L) M]
    apply mul_le_mul hk _ (norm_nonneg _) (le_max_left _ _)
    rw [← hweight (e z.1) z.2]
    exact hMf _
  change (∫ Y : X, ∫ k : B, J Y k ∂m ∂μX) =
    ∫ k : B, a k * (∫ Y : X, f ((σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
      borelUnipotentLift U (weylInversionMatrix w Y) * (g * k)) ∂μX) ∂m
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [J, e, mul_assoc, integral_const_mul]

variable {ε : A →* ℂˣ} {l : Fin r → ℝ} {χ : Fin r → Fin r → HeckeCharacter K}
  {Λ : Fin r → Fin r → ℂ → ℂ}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

include hOpen hπ hA hσ in
/-- If the normalized flat values untwist to sections, right compact kernel averaging
commutes with the normalized operator on its holomorphy strip. -/
def KPNormalizedFlatCompactAverageStatement : Prop :=
  have := ‹Finite A›;
  have := ‹IsFiniteMeasure m›;
  have := ‹BorelSpace B›;
  have := ‹CompactSpace B›;
  ∀ (w : W) {f : E → ℂ}, f ∈ S ω → avg f ∈ S ω →
    (∀ ν ∈ sourceStrip n l, kpNormalizedFlatSection D N w (flatBorelFamily P f) ν ∈ S ω') →
    ∀ ν ∈ sourceStrip n l, N w (flatBorelFamily P (avg f) ν) = avg (N w (flatBorelFamily P f ν))

set_option maxHeartbeats 1600000 in
include hN hμ hω hl hχ hχinv hΛ hB in
theorem IsKPNormalizedIntertwiningFamily.flatValue_coverRightCompactKernelAverage :
    KPNormalizedFlatCompactAverageStatement (hOpen := hOpen) (hπ := hπ) (hA := hA)
      (hσ := hσ) (ω := ω) (ω' := ω') (N := N) (l := l) B m a := by
  intro w f hf hfa hsec ν hν
  funext g
  have := D.adelic_isTopologicalGroup hOpen
  let H (z : V) := N w (flatBorelFamily P f z)
  have hleft := hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w hfa
    (isFlatBorelFamily_flatBorelFamily P (avg f)) g
  have hH (k : B) : DifferentiableOn ℂ (fun z => a k * H z (g * k)) (sourceStrip n l) :=
    (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w hf
      (isFlatBorelFamily_flatBorelFamily P f) (g * k)).const_mul _
  let hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have he : Continuous (fun k : B => g * (k : E)) := continuous_const.mul continuous_subtype_val
  let C : Compacts E := ⟨range fun k : B => g * (k : E), isCompact_range he⟩
  let e (k : B) : C := ⟨g * (k : E), mem_range_self k⟩
  have heC : Continuous e := he.subtype_mk _
  have hJoint (Q : Compacts V) (hQ : (Q : Set V) ⊆ sourceStrip n l) :
      Continuous (fun z : Q × B => a z.2 * H z.1 (g * z.2)) := by
    let φ (z : Q) := kpNormalizedFlatSection D N w (flatBorelFamily P f) (z : V)
    have hφ (z : Q) : φ z ∈ S ω' := hsec z (hQ z.property)
    let d (z : Q) := compactEnvelopingCoordinate hp (hφ z).1.2.1 (hφ z).1.2.2.1 1 C
    have hd : Continuous d :=
      hN.continuous_kpNormalizedFlatDerivative hμ hω hl hχ hχinv hΛ w hf Q hQ hφ 1 C
    have hdeval : Continuous (fun z : Q × B => d z.1 (e z.2)) :=
      continuous_eval.comp ((hd.comp continuous_fst).prodMk (heC.comp continuous_snd))
    have hφcont : Continuous (fun z : Q × B => φ z.1 (g * z.2)) := by
      refine hdeval.congr fun z => ?_
      change envelopingDerivative P 1 (φ z.1) (g * z.2) = φ z.1 (g * z.2)
      obtain ⟨ψ, hψ⟩ := (hφ z.1).1.2.1 (g * z.2)
      rw [envelopingDerivative_eq_of_slice hp.isOpenMap 1 hψ, ArchimedeanGL.envelopingAction_one]
      have hone := (mem_of_mem_nhds hψ) (1 : InfiniteAdelicGL K r) (by rw [map_one, map_one])
      simpa only [mul_one] using hone.symm
    have hpar : Continuous (fun z : Q × B => kpWeylParameter w (z.1 : V)) :=
      (kpWeylParameterHomeomorph w).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have hproj : Continuous (fun z : Q × B => P (g * (z.2 : E))) :=
      hp.continuous.comp (he.comp continuous_snd)
    have hval : Continuous (fun z : Q × B => H z.1 (g * z.2)) := by
      refine ((continuous_borelIwasawaHeightCharacter.comp (hpar.prodMk hproj)).mul hφcont).congr
        fun z => ?_
      change _ = N w (flatBorelFamily P f (z.1 : V)) (g * z.2)
      rw [← congrFun (flatBorelFamily_kpNormalizedFlatSection (D := D) (N := N) w
        (flatBorelFamily P f) (z.1 : V)) (g * z.2), flatBorelFamily_eq_borelIwasawaHeightCharacter]
      rfl
    exact (a.continuous.comp continuous_snd).mul hval
  have hright : DifferentiableOn ℂ (fun z => avg (H z) g) (sourceStrip n l) := by
    refine differentiableOn_integral_of_bounded m (fun z k => a k * H z (g * k))
      (isOpen_strip n l) hH ?_ ?_
    · intro z hz
      let Q : Compacts V := ⟨{z}, isCompact_singleton⟩
      let q : Q := ⟨z, mem_singleton _⟩
      exact ((hJoint Q (singleton_subset_iff.mpr hz)).comp
        ((continuous_const (y := q)).prodMk continuous_id)).aestronglyMeasurable
    · intro Q hQ hQc
      obtain ⟨M, hM⟩ := (isCompact_range (hJoint ⟨Q, hQc⟩ hQ).norm).bddAbove
      exact ⟨M, fun z hz k => hM (mem_range_self ((⟨z, hz⟩ : (⟨Q, hQc⟩ : Compacts V)), k))⟩
  let T := sourceStrip n l ∩ kpIntertwiningInversionConvergenceSet w l
  have hTo : IsOpen T := (isOpen_strip n l).inter (isOpen_kpIntertwiningInversionConvergenceSet w l)
  have hTne : T.Nonempty := ⟨_, mem_strip_of_dominant n (dominant_basePoint l),
    kpEisensteinConvergenceSet_subset_inversionConvergence w l (dominant_basePoint l)⟩
  obtain ⟨z₀, hzreg, hz₀⟩ := (dense_kpIntertwiningNormalizationRegular n hΛ).exists_mem_open hTo hTne
  have heq (z : V) (hz : z ∈ T) (hreg : IsKPIntertwiningNormalizationRegular n Λ z) :
      N w (flatBorelFamily P (avg f) z) g = avg (H z) g := by
    have hnorm := hN.eq_factor_mul_integral_of_inversions hμ hω hl hχ hχinv hΛ w hf
      (isFlatBorelFamily_flatBorelFamily P f) z hz hreg
    have hnormAvg := hN.eq_factor_mul_integral_of_inversions hμ hω hl hχ hχinv hΛ w hfa
      (isFlatBorelFamily_flatBorelFamily P (avg f)) z hz hreg
    have hbound := (kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ
      hω hl hf).flatBorelFamily D z
    have hfz := continuous_flatBorelFamily_apply hp.continuous hf.1.1 z
    rw [hnormAvg g, flatBorelFamily_coverRightCompactKernelAverage B m a hB,
      borelIntertwiningIntegral_coverRightCompactKernelAverage B m a hB hμ
        (w := w) (l := fun i => l i + (z i).re) hz.2 hfz hbound]
    change kpIntertwiningNormalizationFactor n Λ w z *
        (∫ k : B, a k * borelIntertwiningIntegral U μ w (flatBorelFamily P f z) (g * k) ∂m) =
      ∫ k : B, a k * N w (flatBorelFamily P f z) (g * k) ∂m
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change _ = a k * N w (flatBorelFamily P f z) (g * k)
    rw [hnorm (g * k)]
    ring
  have ha := analyticOnNhd_of_differentiableOn (isOpen_strip n l) hleft
  have hb := analyticOnNhd_of_differentiableOn (isOpen_strip n l) hright
  refine ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_strip n l).isPreconnected hz₀.1 ?_ hν
  filter_upwards [hTo.mem_nhds hz₀, (isOpen_kpIntertwiningNormalizationRegular n Λ).mem_nhds hzreg]
    with z hz hreg
  exact heq z hz hreg

end Langlands.KazhdanPatterson
