import Langlands.Covering.KazhdanPatterson.KPComplexRegularSection
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteCut

/-! # Product cutoffs away from the singular locus at complex places -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 360000
namespace Langlands.KazhdanPatterson
open Global ArchimedeanGL KPArchRadial KPArchRadial.ComplexPlace
open BaseChange JacquetLanglands NumberField Filter Langlands.Analysis
open _root_.MeasureTheory Langlands.TraceFormula.ArchimedeanUnitary
open scoped Classical _root_.Topology Manifold ContDiff Matrix.Norms.Operator CompactlySupported
open private isSigmaRegular_one_iff from Langlands.BaseChange.RegularSetOpenConull
open private complex_mixed_eval from Langlands.Covering.KazhdanPatterson.KPComplexRegularSection
attribute [local instance] trivialCoefficientAction

variable {r : ℕ}
local notation "G" => GeneralLinear r ℂ
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "J" => 𝓘(ℝ, M)

private local instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

/-- Almost every complex matrix group element is regular, for any Haar measure. -/
theorem kpComplex_ae_discriminant_ne_zero [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] : ∀ᵐ y ∂μ, weylDiscriminant y ≠ 0 := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let m := Module.finrank ℂ M
  let b := Module.finBasis ℂ M
  let e : M ≃L[ℂ] (Fin m → ℂ) := b.equivFun.toContinuousLinearEquiv
  obtain ⟨p,hp,hreg⟩ := exists_sigmaRegular_polynomial (n := r) (isCyclicAlgebra_one (F := ℂ)) b
  let ν₀ : Measure ℂ := Measure.addHaar
  let ν := Measure.pi fun _ : Fin m => ν₀
  have : ν.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  let Z := {X : M | MvPolynomial.eval (e X) p = 0}
  have hz : MeasurableSet Z :=
    (isClosed_eq ((MvPolynomial.continuous_eval p).comp e.continuous) continuous_const).measurableSet
  have hzero : ν.map e.symm Z = 0 := by
    rw [Measure.map_apply e.symm.continuous.measurable hz]
    have he : e.symm ⁻¹' Z = {x | MvPolynomial.eval x p = 0} := by
      ext x
      change MvPolynomial.eval (e (e.symm x)) p = 0 ↔ _
      rw [e.apply_symm_apply]
      rfl
    rw [he]
    simpa only [not_not] using ae_iff.mp (ae_eval_ne_zero ν₀ m p hp)
  have : (ν.map e.symm).IsAddHaarMeasure := e.symm.isAddHaarMeasure_map ν
  have h := measure_preimage_unitsVal_eq_zero (ν.map e.symm) μ
    Units.isOpenEmbedding_val.isOpen_range hz hzero
  have ha : ∀ᵐ y ∂μ, y.val ∉ Z := by
    rw [ae_iff]
    simp only [not_not]
    exact h
  filter_upwards [ha] with y hy
  have hr := (isSigmaRegular_one_iff y).mp ((hreg y).mpr hy)
  have hd := det_ordinaryWeylDifferential y hr
  exact hd.2 ▸ hd.1.ne_zero

private theorem ae_comap_hom {H Y : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y)
    [ν.IsHaarMeasure] (q : H →* Y) (hq : Continuous q) (hs : Function.Surjective q)
    (P : Y → Prop) (hm : MeasurableSet {y | P y}) (hp : ∀ᵐ y ∂ν, P y) :
    ∀ᵐ x ∂μ, P (q x) := by
  have hm' : MeasurableSet {p : H × Y | P (p.2 * q p.1)} :=
    hm.preimage (continuous_snd.mul (hq.comp continuous_fst)).measurable
  have ha : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (y * q x) := by
    apply (Measure.ae_ae_comm (p := fun x y => P (y * q x)) hm').mp
    exact Eventually.of_forall fun x => (quasiMeasurePreserving_mul_right ν (q x)).ae (p := P) hp
  obtain ⟨y,hy⟩ := ha.exists
  obtain ⟨z,rfl⟩ := hs y
  filter_upwards [(measurePreserving_mul_left μ z⁻¹).quasiMeasurePreserving.ae
    (p := fun x => P (q z * q x)) hy] with x hx
  change P (q z * q (z⁻¹ * x)) at hx
  rwa [← map_mul, mul_inv_cancel_left] at hx

/-- The same nullity assertion along a continuous surjection from a second
countable locally compact group. -/
theorem kpComplex_ae_discriminant_projection {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    (q : H →* G) (hq : Continuous q) (hs : Function.Surjective q) :
    ∀ᵐ x ∂μ, weylDiscriminant (q x) ≠ 0 := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let ν : Measure G := Measure.haar
  exact ae_comap_hom μ ν q hq hs (fun y => weylDiscriminant y ≠ 0)
    (isOpen_ne_fun continuous_weylDiscriminant continuous_const).measurableSet
    (kpComplex_ae_discriminant_ne_zero (r := r) ν)

/-- Local factor of the regular cutoff, vanishing for `m * ‖D‖ ≤ 1`. -/
def kpComplexRegularFactor (m : ℕ) (y : G) : ℂ :=
  Real.smoothTransition ((m : ℝ) * ‖weylDiscriminant y‖ - 1)

theorem norm_kpComplexRegularFactor_le_one (m : ℕ) (y : G) :
    ‖kpComplexRegularFactor m y‖ ≤ 1 := by
  rw [kpComplexRegularFactor, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem kpComplexRegularFactor_eventually_one (y : G) (hy : weylDiscriminant y ≠ 0) :
    ∀ᶠ m in atTop, kpComplexRegularFactor m y = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖weylDiscriminant y‖)
  filter_upwards [eventually_ge_atTop N] with m hm
  have ht := (div_lt_iff₀ (norm_pos_iff.mpr hy)).mp (hN.trans_le (Nat.cast_le.mpr hm))
  rw [kpComplexRegularFactor, Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one]

theorem kpComplexRegularFactor_zero_near (m : ℕ) (y : G) (hy : weylDiscriminant y = 0) :
    ∀ᶠ z in 𝓝 y, kpComplexRegularFactor m z = 0 := by
  have hd : Continuous (fun z : G => (m : ℝ) * ‖weylDiscriminant z‖) :=
    continuous_const.mul continuous_weylDiscriminant.norm
  have h : (m : ℝ) * ‖weylDiscriminant y‖ < 1 := by simp [hy]
  filter_upwards [hd.continuousAt.eventually_lt continuousAt_const h] with z hz
  rw [kpComplexRegularFactor, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz.le),
    Complex.ofReal_zero]

theorem contMDiff_kpComplexRegularFactor (m : ℕ) :
    ContMDiff J 𝓘(ℝ, ℂ) ∞ (kpComplexRegularFactor (r := r) m) := by
  intro y
  by_cases hy : weylDiscriminant y = 0
  · exact (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (kpComplexRegularFactor_zero_near m y hy)
  let f := fun z : ℂ => (Real.smoothTransition ((m : ℝ) * ‖z‖ - 1) : ℂ)
  have hf : ContDiffAt ℝ ∞ f (weylDiscriminant y) := by
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp
    apply Real.smoothTransition.contDiffAt.comp
    exact (contDiffAt_const.mul (contDiffAt_norm ℂ hy)).sub contDiffAt_const
  exact hf.comp_contMDiffAt (contMDiff_kpComplexDiscriminant y)

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
local notation "V" => NumberField.InfinitePlace K
local notation "A" => InfiniteAdelicGL K (r+1)
local notation "T" => SmoothCompactKernel K (r+1)
local notation "U" => ArchimedeanGL K (r+1)
local notation "I" => 𝓘(ℝ, ArchimedeanMatrix K (r+1))
local notation "e" => archimedeanGLCoordinates K (r+1)
local notation "ev" => infiniteCoordinates K (r+1)
local notation "q" => fun v : V => linearModel (IsTotallyComplex.isComplex v) (r+1)

/-- A product of invariant cutoffs, one per infinite place. -/
def kpComplexRegularCutoff (m : ℕ) (x : A) : ℂ :=
  ∏ v : V, kpComplexRegularFactor m ((q) v (ev x v))

theorem norm_kpComplexRegularCutoff_le_one (m : ℕ) (x : A) :
    ‖kpComplexRegularCutoff m x‖ ≤ 1 := by
  rw [kpComplexRegularCutoff, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => norm_kpComplexRegularFactor_le_one _ _)

theorem kpComplexRegularCutoff_ae_one {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    (p : H →* A) (hp : Continuous p) (hs : Function.Surjective p) :
    ∀ᵐ x ∂μ, ∀ᶠ m in atTop, kpComplexRegularCutoff m (p x) = 1 := by
  have ha : ∀ᵐ x ∂μ, ∀ v : V, weylDiscriminant ((q) v (ev (p x) v)) ≠ 0 := by
    refine ae_all_iff.mpr fun v => ?_
    let f := (Pi.evalMonoidHom _ v).comp ((ev).toMonoidHom.comp p)
    refine kpComplex_ae_discriminant_projection μ (((q) v).toMonoidHom.comp f)
      (((q) v).continuous.comp ((continuous_apply v).comp ((ev).continuous.comp hp)))
      (((q) v).surjective.comp ?_)
    intro y
    obtain ⟨x, hx⟩ := hs ((ev).symm (Function.update 1 v y))
    refine ⟨x, ?_⟩
    change ev (p x) v = y
    rw [hx, ContinuousMulEquiv.apply_symm_apply, Function.update_self]
  filter_upwards [ha] with x hx
  filter_upwards [eventually_all.mpr fun v => kpComplexRegularFactor_eventually_one _ (hx v)]
    with m hm
  exact Finset.prod_eq_one fun v _ => hm v

theorem kpComplexRegularCutoff_zero_near (m : ℕ) (x : A) (v : V)
    (hx : ¬ IsRegularSemisimple (ev x v)) :
    ∀ᶠ z in 𝓝 x, kpComplexRegularCutoff m z = 0 := by
  have h : weylDiscriminant (ev x v) = 0 :=
    of_not_not fun hn => hx (kpRegular_of_discriminant hn)
  have hy : weylDiscriminant ((q) v (ev x v)) = 0 := by
    let φ := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v)
    change weylDiscriminant (Matrix.GeneralLinearGroup.map φ.toRingHom (ev x v)) = 0
    rw [← map_weylDiscriminant, h, map_zero]
  have hc := ((q) v).continuous.comp ((continuous_apply v).comp (ev).continuous)
  filter_upwards [(hc.tendsto x).eventually (kpComplexRegularFactor_zero_near m _ hy)] with z hz
  exact Finset.prod_eq_zero (Finset.mem_univ v) hz

private local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
  constructor
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff

theorem smooth_kpComplexRegularCutoff (m : ℕ) :
    kpComplexRegularCutoff (K := K) (r := r) m ∈ smoothFunctions K (r+1) := by
  intro x
  change ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y : U => ∏ v : V,
    kpComplexRegularFactor m ((q) v (ev ((e).symm y) v))) x
  apply ContMDiffAt.prod
  intro v _
  simp only [complex_mixed_eval]
  exact (contMDiff_kpComplexRegularFactor m _).comp x (contMDiff_complexPlaceGLProjection
    ⟨v, IsTotallyComplex.isComplex v⟩ x)

theorem continuous_kpComplexRegularCutoff (m : ℕ) :
    Continuous (kpComplexRegularCutoff (K := K) (r := r) m) := by
  exact continuous_finsetProd _ fun v _ => (contMDiff_kpComplexRegularFactor m).continuous.comp
    (((q) v).continuous.comp ((continuous_apply v).comp (ev).continuous))

/-- Restriction by a smooth cutoff with support in the regular locus. -/
def kpArchRegularCut (m : ℕ) (g : T) : T :=
  ⟨⟨kpComplexRegularCutoff m * g.val.val, fun x =>
    (smooth_kpComplexRegularCutoff m x).mul (g.val.property x)⟩,
    (smoothCompactKernel_hasCompactSupport K (r+1) g).mul_left⟩

theorem kpArchRegularCut_regular (m : ℕ) (g : T) :
    KPArchRegularKernel (kpArchRegularCut m g) := by
  intro x hx v
  by_contra h
  have he : kpComplexRegularCutoff m =ᶠ[𝓝 x] 0 := kpComplexRegularCutoff_zero_near m _ v h
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) (tsupport_mul_subset_left hx)

theorem KPArchPureKernel.regularCut {g : T} (hg : KPArchPureKernel g) (m : ℕ) :
    KPArchPureKernel (kpArchRegularCut m g) := by
  obtain ⟨b,hb⟩ := hg
  let c (v : V) := kpComplexRegularFactor m ∘ (q) v
  have hc (v : V) : Continuous (c v) :=
    (contMDiff_kpComplexRegularFactor m).continuous.comp ((q) v).continuous
  refine ⟨fun v => ⟨⟨fun y => c v y * b v y, (hc v).mul (b v).continuous⟩,
    (b v).hasCompactSupport.mul_left⟩, fun x => ?_⟩
  change kpComplexRegularCutoff m x * g.val.val x = _
  rw [hb]
  change (∏ v, c v (ev x v)) * (∏ v, b v (ev x v)) = ∏ v, c v (ev x v) * b v (ev x v)
  rw [Finset.prod_mul_distrib]

/-- Convergence holds on a group mapping onto the infinite group as well,
with no finiteness condition on the kernel of the homomorphism. -/
theorem tendsto_kpComplexRegularCutoff_integral {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    (p : H →* A) (hp : Continuous p) (hs : Function.Surjective p)
    {f : H → ℂ} (hf : Integrable f μ) :
    Tendsto (fun m => ∫ x, kpComplexRegularCutoff m (p x) * f x ∂μ)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) _ hf.norm
  · intro m
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_kpComplexRegularCutoff_le_one m _)
  · filter_upwards [kpComplexRegularCutoff_ae_one μ p hp hs] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with m hm
    rw [hm, one_mul]
  · intro m
    exact ((continuous_kpComplexRegularCutoff m).comp hp).aestronglyMeasurable.mul
      hf.aestronglyMeasurable

open Langlands.TraceFormula
private local instance : SecondCountableTopology A := infiniteGL_secondCountableTopology K (r+1)

theorem tendsto_kpArchRegularCut_pairing [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [μ.IsHaarMeasure] (g : T) {Θ : A → ℂ} (hΘ : LocallyIntegrable Θ μ) :
    Tendsto (fun m => ∫ x, (kpArchRegularCut m g).val.val x * Θ x ∂μ)
      atTop (𝓝 (∫ x, g.val.val x * Θ x ∂μ)) := by
  have hi : Integrable (fun x => g.val.val x * Θ x) μ :=
    hΘ.integrable_smul_left_of_hasCompactSupport (kernelToContinuousMap K (r+1) g).continuous
      (smoothCompactKernel_hasCompactSupport K (r+1) g)
  simpa only [MonoidHom.id_apply, kpArchRegularCut, Pi.mul_apply, mul_assoc] using
    tendsto_kpComplexRegularCutoff_integral μ (MonoidHom.id A) continuous_id Function.surjective_id hi

end Langlands.KazhdanPatterson
