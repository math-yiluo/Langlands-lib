import Langlands.Covering.KazhdanPatterson.KPIntertwiningSeparatedKernels
import Langlands.Covering.KazhdanPatterson.KPFixedLevelFiniteSliceExpansion
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion
import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerHolomorphyProof
import Langlands.Covering.KazhdanPatterson.KPSectionIntertwiningMajorant

/-! # Finite factorization of the flat intertwining integral -/

noncomputable section

open Filter Matrix MeasureTheory NumberField Set
open Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open scoped Classical NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (w : Equiv.Perm (Fin r))

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Roots" => permutationInversions r w⁻¹
local notation "B∞" => kpArchimedeanIntertwiningArgument D hA w
local notation "Bf" => kpFiniteIntertwiningArgument D hA w
local notation "H" => fun (ν : Fin r → ℂ) (e : E) => borelIwasawaHeightCharacter ν (p e)
local notation "W" => fun (l : Fin r → ℝ) (e : E) =>
  iwasawaWeight K r (fun i => l i + borelRho r i) (p e)

private local instance : TopologicalSpace E := D.adelicTopology
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : MeasurableSpace (InfiniteAdeles K) := borel _
private local instance : MeasurableSpace (FiniteAdeles K) := borel _
private local instance : BorelSpace (InfiniteAdeles K) := ⟨rfl⟩
private local instance : BorelSpace (FiniteAdeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (InfiniteAdeles K) :=
  infiniteAdeles_secondCountableTopology K
private local instance : SecondCountableTopology (FiniteAdeles K) :=
  finiteAdeles_secondCountableTopology K

variable (μ : Measure (Adeles K)) (μArch : Measure (InfiniteAdeles K))
  (μFin : Measure (FiniteAdeles K)) [SigmaFinite μArch] [SigmaFinite μFin]

local notation "μα" => Measure.pi (fun _ : Roots => μArch)
local notation "μf" => Measure.pi (fun _ : Roots => μFin)
local notation "μa" => Measure.pi (fun _ : Roots => μ)
local notation "liftFamily" => kpNumberFieldUnipotentLiftFamily D hOpen hπ

private theorem pi_neZero {I X : Type*} [Fintype I] [MeasurableSpace X]
    (m : Measure X) [SigmaFinite m] [NeZero m] : NeZero (Measure.pi (fun _ : I => m)) := by
  refine ⟨Measure.measure_univ_ne_zero.mp ?_⟩
  rw [Measure.pi_univ]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _

private theorem integrable_pulledBackWeight {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace (AdeleQuotient K)] {q : G →* AdelicGL K r} {s : RationalGL K r →* G}
    (U : UnipotentLiftFamily q s) (g : G) (hμ : IsCovolumeOneAdeleHaar μ)
    (l : Fin r → ℝ) (hl : IsKPEisensteinDominant l) :
    Integrable (fun Y : Roots → Adeles K => iwasawaWeight K r (fun i => l i + borelRho r i)
      (q ((s (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
        borelUnipotentLift U (weylInversionMatrix w Y) * g))) μa := by
  let F₀ := borelIntertwiningIntegrand (UnipotentLiftFamily.identity K r) w
    (kpEisensteinSphericalWeight l) (q g)
  have heq (Y : Roots → Adeles K) :
      iwasawaWeight K r (fun i => l i + borelRho r i)
        (q ((s (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
          borelUnipotentLift U (weylInversionMatrix w Y) * g)) = ‖F₀ Y‖ := by
    simp only [F₀, borelIntertwiningIntegrand, kpEisensteinSphericalWeight, map_mul, map_inv,
      U.map_rational, map_borelUnipotentLift, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (iwasawaWeight_pos K r _ _)]
    have hid := map_borelUnipotentLift (UnipotentLiftFamily.identity K r) (weylInversionMatrix w Y)
    change borelUnipotentLift (UnipotentLiftFamily.identity K r) (weylInversionMatrix w Y) = _ at hid
    rw [hid]
  simp_rw [heq]
  exact (integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight
    l hl μ hμ w (q g)).norm

private theorem integrable_factors_of_positive {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {m' : Measure Y} [SigmaFinite m] [SigmaFinite m'] [NeZero m] [NeZero m']
    {P : X → ℝ} {Q : Y → ℝ} (hP : ∀ x, 0 < P x) (hQ : ∀ y, 0 < Q y)
    (h : Integrable (fun z : X × Y => P z.1 * Q z.2) (m.prod m')) :
    Integrable P m ∧ Integrable Q m' := by
  obtain ⟨y, hy⟩ := h.prod_left_ae.exists
  obtain ⟨x, hx⟩ := h.prod_right_ae.exists
  exact ⟨(integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (hQ y).ne') _).mp hy,
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (hP x).ne') _).mp hx⟩

include hOpen hπ in
/-- An integrable spherical majorant on adelic inversion coordinates gives an integrable
majorant on each of the two separated coordinate spaces. -/
theorem integrable_kpIntertwiningSeparatedWeights_of_integrable [NeZero μArch] [NeZero μFin]
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (a b : D.RestrictedLocalCovers)
    (ha : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
    {c : ℝ≥0} (hc : 0 < c)
    (hSplit : μ.map (adeleCoordinateSplit K) = c • μArch.prod μFin)
    (l : Fin r → ℝ)
    (hF : Integrable (fun Y : Roots → Adeles K => W l
      ((σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
        borelUnipotentLift (liftFamily σ hA hσ) (weylInversionMatrix w Y) * D.coverMap b)) μa) :
    Integrable (fun x => W l (B∞ a b x).val) μα ∧ Integrable (fun y => W l (Bf a b y)) μf := by
  let _ : NeZero μα := pi_neZero μArch
  let _ : NeZero μf := pi_neZero μFin
  let U := liftFamily σ hA hσ
  let F : (Roots → Adeles K) → ℝ := fun Y => W l
    ((σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
      borelUnipotentLift U (weylInversionMatrix w Y) * D.coverMap b)
  let e := adeleCoordinatesSplit K Roots
  have he : MeasurePreserving e μa (c ^ Fintype.card Roots • Measure.prod μα μf) :=
    ⟨e.measurable, map_adeleCoordinatesSplit_eq_smul_prod μ μArch μFin hSplit⟩
  have hprod : Integrable (F ∘ e.symm) (Measure.prod μα μf) :=
    (integrable_smul_measure
      (by exact_mod_cast (pow_pos hc (Fintype.card Roots)).ne') ENNReal.coe_ne_top).mp
      (he.symm.integrable_comp_of_integrable hF)
  have heq : F ∘ e.symm = fun z => W l (B∞ a b z.1).val * W l (Bf a b z.2) := by
    funext z
    have h := congrArg norm (kpIntertwiningKernel_height_split D hA w hOpen hπ σ hσ a b ha
      (fun i => ((l i + borelRho r i : ℝ) : ℂ)) z.1 z.2)
    have hz : e.symm z = fun i => (z.1 i, z.2 i) :=
      funext (adeleCoordinatesSplit_symm_apply z.1 z.2)
    rw [Function.comp_apply, hz]
    simpa only [borelIntertwiningIntegrand, norm_mul, norm_borelIwasawaHeightCharacter,
      Complex.ofReal_re, U, F] using h
  rw [heq] at hprod
  exact integrable_factors_of_positive (fun _ => iwasawaWeight_pos K r _ _)
    (fun _ => iwasawaWeight_pos K r _ _) hprod

include hOpen hπ in
/-- In the dominant chamber the spherical majorant is integrable on each of
the two separated spaces of inversion coordinates. -/
theorem integrable_kpIntertwiningSeparatedWeights [NeZero μArch] [NeZero μFin]
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (a b : D.RestrictedLocalCovers)
    (ha : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
    (hμ : IsCovolumeOneAdeleHaar μ) {c : ℝ≥0} (hc : 0 < c)
    (hSplit : μ.map (adeleCoordinateSplit K) = c • μArch.prod μFin)
    (l : Fin r → ℝ) (hl : IsKPEisensteinDominant l) :
    Integrable (fun x => W l (B∞ a b x).val) μα ∧ Integrable (fun y => W l (Bf a b y)) μf := by
  let _ : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  exact integrable_kpIntertwiningSeparatedWeights_of_integrable D hOpen hπ hA w μ μArch μFin
    σ hσ a b ha hc hSplit l
    (integrable_pulledBackWeight w μ (liftFamily σ hA hσ) (D.coverMap b) hμ l hl)

private theorem mul_translate_bound {M C a b d v : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hv : v ≤ M * d) (hd : d ≤ C * b) : a * v ≤ (M * C) * (b * a) := by
  calc
    a * v ≤ a * (M * d) := mul_le_mul_of_nonneg_left hv ha
    _ ≤ a * (M * (C * b)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hM) ha
    _ = _ := by ring

private theorem norm_height_mul_rightTranslate_le {G : Type*} [Group G]
    (q : G →* AdelicGL K r) {f : G → ℂ}
    {s : Fin r → ℝ} {M : ℝ} (hM : 0 < M) (hbound : ∀ u, ‖f u‖ ≤ M * iwasawaWeight K r s (q u))
    (ν : Fin r → ℂ) (z : G)
    (C : ℝ) (hC : ∀ u, iwasawaWeight K r s (u * q z) ≤ C * iwasawaWeight K r s u) (u : G) :
    ‖borelIwasawaHeightCharacter ν (q u) * f (u * z)‖ ≤
      (M * C) * iwasawaWeight K r (s + fun i => (ν i).re) (q u) := by
  let t (i : Fin r) := (ν i).re
  let a := iwasawaWeight K r t (q u)
  let b := iwasawaWeight K r s (q u)
  have hright : iwasawaWeight K r s (q (u * z)) ≤ C * b :=
    (congrArg (iwasawaWeight K r s) (map_mul q u z)).le.trans (hC (q u))
  calc
    ‖borelIwasawaHeightCharacter ν (q u) * f (u * z)‖ =
        ‖borelIwasawaHeightCharacter ν (q u)‖ * ‖f (u * z)‖ := norm_mul _ _
    _ = a * ‖f (u * z)‖ :=
      congrArg (· * ‖f (u * z)‖) (norm_borelIwasawaHeightCharacter ν (q u))
    _ ≤ (M * C) * (b * a) :=
      mul_translate_bound hM.le (iwasawaWeight_pos K r t (q u)).le (hbound (u * z)) hright
    _ = _ := congrArg ((M * C) * ·) (iwasawaWeight_add s t (q u)).symm

private theorem integrable_height_mul_rightTranslate {G : Type*} [Group G]
    (q : G →* AdelicGL K r) {X : Type*} [MeasurableSpace X] {m : Measure X}
    (g : X → G) {f : G → ℂ}
    {s : Fin r → ℝ} {M : ℝ} (hM : 0 < M) (hbound : ∀ u, ‖f u‖ ≤ M * iwasawaWeight K r s (q u))
    (ν : Fin r → ℂ) (z : G)
    (hMeas : AEStronglyMeasurable
      (fun x => borelIwasawaHeightCharacter ν (q (g x)) * f (g x * z)) m)
    (hW : Integrable (fun x => iwasawaWeight K r (s + fun i => (ν i).re) (q (g x))) m) :
    Integrable (fun x => borelIwasawaHeightCharacter ν (q (g x)) * f (g x * z)) m := by
  obtain ⟨C, _, hC⟩ :=
    exists_iwasawaWeight_mul_le_of_isCompact K r s (isCompact_singleton (x := q z))
  exact (hW.const_mul (M * C)).mono' hMeas
    (ae_of_all _ fun x => norm_height_mul_rightTranslate_le q hM hbound ν z C
      (fun u => hC u (q z) (Set.mem_singleton _)) (g x))

private theorem continuous_fixed_borelIwasawaHeightCharacter (ν : Fin r → ℂ) :
    Continuous (borelIwasawaHeightCharacter (K := K) ν) :=
  Continuous.uncurry_left (f := borelIwasawaHeightCharacter (K := K)) ν
    continuous_borelIwasawaHeightCharacter

include hOpen hπ in
private theorem integrable_kpHeight_mul_rightTranslate {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {m : Measure X}
    {g : X → E} (hg : Continuous g) {f : E → ℂ} (hf : Continuous f)
    {l : Fin r → ℝ} (hbound : HasKPEisensteinSphericalBound D l f) (ν : Fin r → ℂ) (z : E)
    (hW : Integrable (fun x => W (fun i => l i + (ν i).re) (g x)) m) :
    Integrable (fun x => H ν (g x) * f (g x * z)) m := by
  let _ := D.adelic_isTopologicalGroup hOpen
  obtain ⟨M, hM, hbound⟩ := hbound
  have hExp : (fun i => l i + (ν i).re + borelRho r i) =
      (fun i => l i + borelRho r i) + (fun i => (ν i).re) := by
    funext i
    exact add_right_comm _ _ _
  simp only [hExp] at hW
  have hh := (continuous_fixed_borelIwasawaHeightCharacter (K := K) ν).comp
    ((kpNumberFieldAdelicProjection_continuous D hOpen hπ).comp hg)
  exact integrable_height_mul_rightTranslate p g hM hbound ν z
    (hh.mul (hf.comp (hg.mul continuous_const))).aestronglyMeasurable hW

/-- The archimedean integral of one right-slice profile in the flat kernel. -/
def kpArchimedeanProfileIntegral (a b : D.RestrictedLocalCovers) (f : E → ℂ) (t : E)
    (ν : Fin r → ℂ) : ℂ :=
  ∫ x, H ν (B∞ a b x).val * f ((B∞ a b x).val * t) ∂μα

/-- The finite integral of one coefficient in the right-slice expansion. -/
def kpFiniteCoefficientIntegral (a b : D.RestrictedLocalCovers) {m : ℕ} (f : E → ℂ)
    (t : Fin m → E) (d : Fin m → kpPureArchimedeanSubgroup D) (j : Fin m)
    (ν : Fin r → ℂ) : ℂ :=
  ∫ y, H ν (Bf a b y) * kpFiniteSliceCoefficients D f t d (Bf a b y) j ∂μf

/-- Integrating separated profiles and coefficients gives a product formula whenever
the factors are individually integrable. -/
theorem kpBorelIntertwiningIntegral_eq_sum_profiles_of_integrable
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (a b : D.RestrictedLocalCovers)
    (ha : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
    {c : ℝ≥0} (hSplit : μ.map (adeleCoordinateSplit K) = c • μArch.prod μFin)
    {m : ℕ} (f : E → ℂ) (t : Fin m → E) (q : E → Fin m → ℂ)
    (hExp : ∀ e : E, AdelicGL.infinite K r (p e) = 1 → ∀ u : kpPureArchimedeanSubgroup D,
      f (u.val * e) = ∑ j, q e j * f (u.val * t j))
    (ν : Fin r → ℂ)
    (hP : ∀ j, Integrable (fun x => H ν (B∞ a b x).val * f ((B∞ a b x).val * t j)) μα)
    (hQ : ∀ j, Integrable (fun y => H ν (Bf a b y) * q (Bf a b y) j) μf) :
    borelIntertwiningIntegral (liftFamily σ hA hσ) μ w (flatBorelFamily p f ν) (D.coverMap b) =
      (c ^ Fintype.card Roots : ℝ≥0) • ∑ j,
        kpArchimedeanProfileIntegral D hA w μArch a b f (t j) ν *
          ∫ y, H ν (Bf a b y) * q (Bf a b y) j ∂μf := by
  let X := Roots → InfiniteAdeles K
  let Y := Roots → FiniteAdeles K
  let U := liftFamily σ hA hσ
  let P (j : Fin m) (x : X) := H ν (B∞ a b x).val * f ((B∞ a b x).val * t j)
  let Q (j : Fin m) (y : Y) := H ν (Bf a b y) * q (Bf a b y) j
  let e := adeleCoordinatesSplit K Roots
  have he : MeasurePreserving e μa (c ^ Fintype.card Roots • Measure.prod μα μf) :=
    ⟨e.measurable, map_adeleCoordinatesSplit_eq_smul_prod μ μArch μFin hSplit⟩
  let F := borelIntertwiningIntegrand U w (flatBorelFamily p f ν) (D.coverMap b)
  have hF : (fun z : X × Y => F (e.symm z)) = fun z => ∑ j, P j z.1 * Q j z.2 := by
    funext z
    have hz : e.symm z = fun i => (z.1 i, z.2 i) :=
      funext (adeleCoordinatesSplit_symm_apply z.1 z.2)
    rw [hz]
    exact kpIntertwiningKernel_flat_split D hA w hOpen hπ σ hσ f t q hExp a b ha ν z.1 z.2
  change (∫ z, F z ∂μa) = (c ^ Fintype.card Roots : ℝ≥0) •
    ∑ j, (∫ x, P j x ∂μα) * ∫ y, Q j y ∂μf
  rw [← he.symm.integral_comp' F, integral_smul_nnreal_measure, hF,
    integral_finsetSum _ (fun j _ => (hP j).mul_prod (hQ j))]
  exact congrArg (fun z : ℂ => (c ^ Fintype.card Roots : ℝ≥0) • z)
    (Finset.sum_congr rfl fun j _ => integral_prod_mul (P j) (Q j))

/-- The finite integral of a coefficient recovered from fixed test sections. -/
def kpFixedLevelFiniteCoefficientIntegral (a b : D.RestrictedLocalCovers) {m : ℕ}
    (d : Fin m → kpPureArchimedeanSubgroup D) (test : Fin m → E → ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) (ν : Fin r → ℂ) : ℂ :=
  ∫ y, H ν (Bf a b y) * kpFixedLevelFiniteSliceCoefficients D d test C (Bf a b y) j ∂μf

/-- A fixed-level expansion gives the same finite coefficient integrals for every input
section of the given level and inducing character. The archimedean and finite weights
bound the slices of the input and the slices of the test sections, respectively. -/
theorem kpBorelIntertwiningIntegral_eq_sum_fixedLevelProfiles
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (a b : D.RestrictedLocalCovers)
    (ha : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
    {c : ℝ≥0} (hSplit : μ.map (adeleCoordinateSplit K) = c • μArch.prod μFin)
    {m : ℕ} {f : E → ℂ} (hf : Continuous f) {l : Fin r → ℝ}
    (hbound : HasKPEisensteinSphericalBound D l f) (t : Fin m → E)
    (d : Fin m → kpPureArchimedeanSubgroup D) (test : Fin m → E → ℂ)
    (htest : ∀ i, Continuous (test i) ∧ HasKPEisensteinSphericalBound D l (test i))
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hExp : ∀ e : E, AdelicGL.infinite K r (p e) = 1 → ∀ u : kpPureArchimedeanSubgroup D,
      f (u.val * e) = ∑ j, kpFixedLevelFiniteSliceCoefficients D d test C e j * f (u.val * t j))
    (ν : Fin r → ℂ)
    (hWArch : Integrable (fun x => W (fun i => l i + (ν i).re) (B∞ a b x).val) μα)
    (hWFin : Integrable (fun y => W (fun i => l i + (ν i).re) (Bf a b y)) μf) :
    borelIntertwiningIntegral (liftFamily σ hA hσ) μ w (flatBorelFamily p f ν) (D.coverMap b) =
      (c ^ Fintype.card Roots : ℝ≥0) • ∑ j,
        kpArchimedeanProfileIntegral D hA w μArch a b f (t j) ν *
          kpFixedLevelFiniteCoefficientIntegral D hA w μFin a b d test C j ν := by
  apply kpBorelIntertwiningIntegral_eq_sum_profiles_of_integrable D hOpen hπ hA w μ μArch μFin
    σ hσ a b ha hSplit f t (kpFixedLevelFiniteSliceCoefficients D d test C) hExp ν
  · intro j
    exact integrable_kpHeight_mul_rightTranslate D hOpen hπ
      (continuous_kpArchimedeanIntertwiningArgument D hA w hOpen hπ σ hσ a b) hf hbound ν (t j) hWArch
  · intro j
    have heq (y : Roots → FiniteAdeles K) :
        H ν (Bf a b y) * kpFixedLevelFiniteSliceCoefficients D d test C (Bf a b y) j =
          ∑ i, C j i * (H ν (Bf a b y) * test i (Bf a b y * (d i).val)) := by
      have hcomm (i : Fin m) : (d i).val * Bf a b y = Bf a b y * (d i).val :=
        (kpCommute_archimedean_finite D _ _ (d i).property
          (infinite_projection_kpFiniteIntertwiningArgument D hA w a b y)).eq
      simp only [kpFixedLevelFiniteSliceCoefficients, Finset.mul_sum, hcomm]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [funext heq]
    exact integrable_finsetSum _ fun i _ =>
      (integrable_kpHeight_mul_rightTranslate D hOpen hπ
        (continuous_kpFiniteIntertwiningArgument D hA w hOpen hπ σ hσ a b)
        (htest i).1 (htest i).2 ν (d i).val hWFin).const_mul _

/-- The flat intertwining integral in the dominant chamber is a finite sum of
products of archimedean profile integrals and finite coefficient integrals. -/
theorem kpBorelIntertwiningIntegral_eq_sum_separated [NeZero μArch] [NeZero μFin]
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (a b : D.RestrictedLocalCovers)
    (ha : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
    (hμ : IsCovolumeOneAdeleHaar μ) {c : ℝ≥0} (hc : 0 < c)
    (hSplit : μ.map (adeleCoordinateSplit K) = c • μArch.prod μFin)
    {m : ℕ} {f : E → ℂ} (hf : Continuous f) {l : Fin r → ℝ}
    (hbound : HasKPEisensteinSphericalBound D l f) (t : Fin m → E)
    (d : Fin m → kpPureArchimedeanSubgroup D)
    (hExp : ∀ e : E, AdelicGL.infinite K r (p e) = 1 → ∀ u : kpPureArchimedeanSubgroup D,
      f (u.val * e) = ∑ j, kpFiniteSliceCoefficients D f t d e j * f (u.val * t j))
    (ν : Fin r → ℂ) (hν : IsKPEisensteinDominant fun i => l i + (ν i).re) :
    borelIntertwiningIntegral (liftFamily σ hA hσ) μ w (flatBorelFamily p f ν) (D.coverMap b) =
      (c ^ Fintype.card Roots : ℝ≥0) • ∑ j,
        kpArchimedeanProfileIntegral D hA w μArch a b f (t j) ν *
        kpFiniteCoefficientIntegral D hA w μFin a b f t d j ν := by
  let X := Roots → InfiniteAdeles K
  let Y := Roots → FiniteAdeles K
  let P (j : Fin m) (x : X) := H ν (B∞ a b x).val * f ((B∞ a b x).val * t j)
  let Q (j : Fin m) (y : Y) := H ν (Bf a b y) * kpFiniteSliceCoefficients D f t d (Bf a b y) j
  obtain ⟨hWArch, hWFin⟩ := integrable_kpIntertwiningSeparatedWeights D hOpen hπ hA w
    μ μArch μFin σ hσ a b ha hμ hc hSplit _ hν
  have hP (j : Fin m) : Integrable (P j) μα :=
    integrable_kpHeight_mul_rightTranslate D hOpen hπ
      (continuous_kpArchimedeanIntertwiningArgument D hA w hOpen hπ σ hσ a b) hf hbound ν (t j) hWArch
  have hQ (j : Fin m) : Integrable (Q j) μf := by
    let M := profileMatrix d (fun j u => f (u.val * t j))
    have hcomm (y : Y) (i : Fin m) : (d i).val * Bf a b y = Bf a b y * (d i).val :=
      (kpCommute_archimedean_finite D _ _ (d i).property
        (infinite_projection_kpFiniteIntertwiningArgument D hA w a b y)).eq
    have heq (y : Y) : Q j y = ∑ i, (M.det⁻¹ * M.adjugate j i) *
        (H ν (Bf a b y) * f (Bf a b y * (d i).val)) := by
      simp only [Q, kpFiniteSliceCoefficients, profileAdjugateCoordinates, Matrix.mulVec,
        dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, hcomm, M]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [funext heq]
    exact integrable_finsetSum _ fun i _ =>
      (integrable_kpHeight_mul_rightTranslate D hOpen hπ
        (continuous_kpFiniteIntertwiningArgument D hA w hOpen hπ σ hσ a b)
        hf hbound ν (d i).val hWFin).const_mul _
  exact kpBorelIntertwiningIntegral_eq_sum_profiles_of_integrable D hOpen hπ hA w μ μArch μFin
    σ hσ a b ha hSplit f t (kpFiniteSliceCoefficients D f t d) hExp ν hP hQ

end Langlands.KazhdanPatterson
