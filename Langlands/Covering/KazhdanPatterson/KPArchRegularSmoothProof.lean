import Langlands.Covering.KazhdanPatterson.KPArchRegularSmoothStatement
import Langlands.Covering.KazhdanPatterson.KPArchRegularLiftProof

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL KPArchRadial JacquetLanglands
open BaseChange KTheory NumberField TraceFormula QuotientIntegration _root_.MeasureTheory
open GlobalClassFieldTheory.Reciprocity LocalClassField
open NormalizedTwoCocycle.Extension (inl projection_surjective)
open scoped Classical Real _root_.Topology
attribute [local instance] trivialCoefficientAction
open scoped Manifold ContDiff Matrix.Norms.Operator
open private signEquiv twoRoots from Langlands.Covering.KazhdanPatterson.KPTraceQuadraticProduct

private theorem eventual_negative_iff {X : Type} [TopologicalSpace X] (f : X → ℝ)
    (hf : Continuous f) {x : X} (hx : f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, f y < 0 ↔ f x < 0 := by
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [hf.continuousAt.eventually_lt continuousAt_const h] with y hy
    exact iff_of_true hy h
  · filter_upwards [continuousAt_const.eventually_lt hf.continuousAt h] with y hy
    exact iff_of_false (not_lt.mpr hy.le) (not_lt.mpr h.le)

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "V" => NumberField.InfinitePlace K
local notation "L" => fun v : V => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "G" => InfiniteAdelicGL K 2
local notation "e" => archimedeanGLCoordinates K 2
local notation "p" => kpPureArchimedeanProjection C.datum
local notation "Γ" => kpPureArchimedeanSubgroup C.datum
local notation "A" => ArchimedeanMatrix K 2
local notation "U" => ArchimedeanGL K 2
local notation "I" => 𝓘(ℝ, A)
local notation "R" => fun g : G => ∀ v, IsRegularSemisimple (infiniteCoordinates K 2 g v)
open NumberField.InfinitePlace.Completion WeilHilbertSymbol

private theorem rootSign_locally_constant (v : V) (g : (L) v)
    (hg : IsRegularSemisimple (g ^ n)) :
    ∀ᶠ z in 𝓝 g, kpArchRootSign n v z = kpArchRootSign n v g := by
  by_cases he : Even n
  case neg => simp [kpArchRootSign, he]
  let F := placeCompletion K (.inr v)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space F := inferInstanceAs (T2Space v.Completion)
  have ht := kpTrace_ne_zero_of_regular_even he g hg
  have hv : Continuous (fun y : (L) v => y.val) := Units.continuous_val
  have ht' := hv.matrix_trace.continuousAt.eventually_ne ht
  by_cases hr : v.IsReal
  · let φ := realPlaceRingEquiv hr
    have hφ : Continuous φ := (isometryEquivRealOfIsReal hr).continuous
    have hd := eventual_negative_iff (fun y : (L) v => φ (-y.val.det))
      (hφ.comp hv.matrix_det.neg) ((map_ne_zero_iff φ φ.injective).mpr (neg_ne_zero.mpr g.det_ne_zero))
    have htr := eventual_negative_iff (fun y : (L) v => φ y.val.trace)
      (hφ.comp hv.matrix_trace) ((map_ne_zero_iff φ φ.injective).mpr ht)
    filter_upwards [ht', hd, htr] with z hz hz₁ hz₂
    rw [kpArchRootSign, kpArchRootSign, dite_eq_left he, dite_eq_left he,
      dite_eq_left hz, dite_eq_left ht]
    apply congrArg
    apply congrArg
    apply (realPlaceRootsEquiv (twoRoots K) hr).injective
    rw [realPlaceRootsEquiv_placeSteinbergSymbol, realPlaceRootsEquiv_placeSteinbergSymbol,
      realQuadraticHilbertSymbol_apply, realQuadraticHilbertSymbol_apply]
    exact if_congr (and_congr hz₁ hz₂) rfl rfl
  · filter_upwards [ht'] with z hz
    have h (a b : Fˣ) : placeSteinbergSymbol (twoRoots K) (.inr v) a b = 1 := by
      change infinitePlaceSteinbergSymbol (twoRoots K) v a b = 1
      rw [infinitePlaceSteinbergSymbol, dite_eq_right hr]
      rfl
    rw [kpArchRootSign, kpArchRootSign, dite_eq_left he, dite_eq_left he,
      dite_eq_left hz, dite_eq_left ht, h, h]

private theorem power_continuousAt (g : G) (hg : (R) (g ^ n)) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ContinuousAt (kpArchCorrectedPower C) g := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  unfold kpArchCorrectedPower
  apply (continuous_kpArchAssembly C.datum C.levels).continuousAt.comp
  apply continuousAt_pi.mpr
  intro v
  let σ := C.datum.localCocycle (.inr v)
  let y := fun z : G => infiniteCoordinates K 2 z v
  have hy : Continuous y := (continuous_apply v).comp (infiniteCoordinates K 2).continuous
  have hp := C.proj (.inr v)
  have hc : Continuous (kpNthPowerLift σ n) := by
    apply (hp.isOpenMap.isQuotientMap hp.continuous (projection_surjective σ)).continuous_iff.mpr
    rw [show kpNthPowerLift σ n ∘ NormalizedTwoCocycle.Extension.projection σ =
      fun t : σ.Extension => t ^ n from funext fun t =>
        (pow_eq_kpNthPowerLift σ (n := n) (fun a => Subtype.ext a.property) t).symm]
    exact continuous_id.pow n
  have hr : IsRegularSemisimple (y g ^ n) := by
    have h := hg v
    rw [map_pow] at h
    exact h
  apply (continuousAt_const (y := inl σ (kpArchRootSign n v (y g))) |>.mul
    (hc.comp hy).continuousAt).congr_of_eventuallyEq
  filter_upwards [(hy.tendsto g).eventually (rootSign_locally_constant v (y g) hr)] with z hz
  change inl σ (kpArchRootSign n v (y z)) * kpNthPowerLift σ n (y z) = _
  rw [hz]
  rfl

private theorem weyl_entry_smooth {𝕜 : Type} [RCLike 𝕜]
    (v : V) (φ : v.Completion ≃+* 𝕜) (hφ : Isometry φ)
    (l : mixedEmbedding.mixedSpace K →ₗ[ℝ] 𝕜)
    (hl : ∀ a, l (InfiniteAdeleRing.ringEquiv_mixedSpace K a) = φ (a v))
    (x : U) (hx : IsRegularSemisimple (infiniteCoordinates K 2 ((e).symm x) v)) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y =>
      (√(‖(weylDiscriminant (infiniteCoordinates K 2 ((e).symm y) v) : v.Completion)‖ ^
        v.mult) : ℂ)) x := by
  let c := fun (i j : Fin 2) (z : A) => l (z i j)
  let d := fun z : A => c 0 0 z * c 1 1 z - c 0 1 z * c 1 0 z
  let f := fun z : A => 4 - (c 0 0 z + c 1 1 z) ^ 2 / d z
  let b := fun y : U => infiniteCoordinates K 2 ((e).symm y) v
  have he (i j : Fin 2) (y : U) : φ ((b y).val i j) = c i j y.val := by
    change φ (((e).symm y).val i j v) = _
    rw [← hl, ← archimedeanGLCoordinates_apply, ContinuousMulEquiv.apply_symm_apply]
  have hd (y : U) : φ (b y).val.det = d y.val := by
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, he, he, he, he]
  have hf (y : U) : φ (weylDiscriminant (b y)) = f y.val := by
    rw [weylDiscriminant_fin_two, map_sub, map_ofNat, map_div₀, map_pow, hd, Matrix.trace_fin_two,
      map_add, he, he]
  have hd0 : d x.val ≠ 0 := by
    rw [← hd]
    exact (map_ne_zero_iff φ φ.injective).mpr (b x).det_ne_zero
  have hf0 : f x.val ≠ 0 := by
    rw [← hf]
    apply (map_ne_zero_iff φ φ.injective).mpr
    have h := det_ordinaryWeylDifferential (b x) hx
    exact h.2 ▸ h.1.ne_zero
  have hc (i j) : ContDiffAt ℝ ∞ (c i j) x.val := by
    let m : A →ₗ[ℝ] 𝕜 := {
      toFun := c i j
      map_add' := fun a b => map_add l (a i j) (b i j)
      map_smul' := fun r a => map_smul l r (a i j) }
    exact m.toContinuousLinearMap.contDiff.contDiffAt
  have hds : ContDiffAt ℝ ∞ d x.val :=
    ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  have hfs : ContDiffAt ℝ ∞ f x.val := by
    simp only [f, div_eq_mul_inv]
    exact contDiffAt_const.sub ((((hc 0 0).add (hc 1 1)).pow 2).mul (hds.inv hd0))
  have hs : ContDiffAt ℝ ∞ (fun z => (√(‖f z‖ ^ v.mult) : ℂ)) x.val :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (((hfs.norm 𝕜 hf0).pow v.mult).sqrt (pow_ne_zero v.mult (norm_ne_zero_iff.mpr hf0)))
  apply (hs.comp_contMDiffAt (Units.contMDiff_val (𝕜 := ℝ) (n := ∞) x)).congr_of_eventuallyEq
  filter_upwards with y
  change (√(‖(weylDiscriminant (b y) : v.Completion)‖ ^ v.mult) : ℂ) = (√(‖f y.val‖ ^ v.mult) : ℂ)
  rw [← hf, hφ.norm_map_of_map_zero (map_zero φ)]

local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
  constructor
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hf : ContDiff ℝ ∞ (Prod.fst : ℂ × ℂ → ℂ) := contDiff_fst
  exact (hf.mul contDiff_snd).contMDiff

local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ := by
  constructor
  intro z hz
  rw [contMDiffAt_iff_contDiffAt]
  exact contDiffAt_inv ℝ hz

private theorem rootWeyl_smooth (x : U) (hx : (R) ((e).symm x)) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (kpArchRootWeyl ∘ (e).symm) x := by
  apply ContMDiffAt.prod (f := fun (v : V) (y : U) =>
    (√(‖(weylDiscriminant (infiniteCoordinates K 2 ((e).symm y) v) : v.Completion)‖ ^ v.mult) : ℂ))
  intro v _
  rcases v.isReal_or_isComplex with hv|hv
  · let l : mixedEmbedding.mixedSpace K →ₗ[ℝ] ℝ := {
      toFun := fun z => z.1 ⟨v,hv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    exact weyl_entry_smooth v (ringEquivRealOfIsReal hv) (isometry_extensionEmbeddingOfIsReal hv)
      l (fun _ => rfl) x (hx v)
  · let l : mixedEmbedding.mixedSpace K →ₗ[ℝ] ℂ := {
      toFun := fun z => z.2 ⟨v,hv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    exact weyl_entry_smooth v (ringEquivComplexOfIsComplex hv) (isometry_extensionEmbedding v)
      l (fun _ => rfl) x (hx v)

private theorem rootWeyl_ne_zero (g : G) (hg : (R) g) : kpArchRootWeyl g ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  have h := det_ordinaryWeylDifferential _ (hg v)
  have hn : (weylDiscriminant (infiniteCoordinates K 2 g v) : v.Completion) ≠ 0 :=
    h.2 ▸ h.1.ne_zero
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pow_pos (norm_pos_iff.mpr hn) _)).ne'

/-- Smooth transfer for covering tests supported over regular semisimple
matrices in all archimedean factors, in the natural lifted atlas. -/
theorem kpArchRegularSmooth : KPArchRegularSmoothStatement := by
  intro K _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro Γ' p' e' I' reg
  have hp := (isFiniteCentralCover_kpPureArchimedeanProjection C.datum C.levels C.proj).isLocalHomeomorph
  let q := e'.toMonoidHom.comp p'
  have hq : IsLocalHomeomorph (e' ∘ p') := e'.toHomeomorph.isLocalHomeomorph.comp hp
  refine ⟨hq, ?_⟩
  let : ChartedSpace (ArchimedeanMatrix K 2) Γ' := hq.liftedChartedSpace
  have hpn (x : ArchimedeanGL K 2) (k : ℕ) : ContMDiffAt I' I' ∞ (fun z => z ^ k) x := by
    induction k with
    | zero => simp only [pow_zero]; exact contMDiffAt_const
    | succ k ih =>
      simp only [pow_succ]
      exact ih.mul (show ContMDiffAt I' I' ∞ id x from contMDiffAt_id)
  have hpow : ∀ x, reg (e'.symm x ^ n) → ContMDiffAt I' I' ∞ (kpArchCorrectedPower C ∘ e'.symm) x := by
    intro x hx
    apply (hq.contMDiffAt_liftedChartedSpace_iff I' I'
      ((power_continuousAt C _ hx).comp e'.symm.continuous.continuousAt)).mpr
    simp only [Function.comp_def, p', kpArchCorrectedPower_projection, map_pow,
      ContinuousMulEquiv.apply_symm_apply]
    exact hpn x n
  refine ⟨q.lieGroup_liftedChartedSpace hq I', hpow, ?_⟩
  intro b hb hbK hr
  have hs := ((kpArchRegularLift K n hζ C b hb.continuous hbK).2.1 hr).1
  let f := kpArchRegularPullback C b
  have hf : f ∈ smoothFunctions K 2 := by
    intro x
    by_cases hx : e'.symm x ^ n ∈ p' '' tsupport b
    · have hg : reg (e'.symm x ^ n) := by
        obtain ⟨y, hy, h⟩ := hx
        rw [← h]
        exact hr y hy
      have hg' : reg (e'.symm x) := by
        intro v
        apply kpRegular_of_regular_pow (n := n)
        rw [← Pi.pow_apply, ← map_pow]
        exact hg v
      have hn : ContMDiffAt I' 𝓘(ℝ, ℂ) ∞ (fun z => kpArchRootWeyl (e'.symm z ^ n)) x := by
        simp only [← map_pow]
        rw [← map_pow] at hg
        exact (rootWeyl_smooth (x ^ n) hg).comp (f := fun z => z ^ n) x (hpn x n)
      have hdiv := hn.div₀ (rootWeyl_smooth x hg') (rootWeyl_ne_zero _ hg')
      exact hdiv.mul ((hb _).comp x (hpow x hg))
    · have hclose := (hbK.isCompact.image hp.continuous).isClosed
      have hu := ((e'.symm.continuous.pow n).tendsto x).eventually
        (hclose.isOpen_compl.mem_nhds hx)
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hu] with y hy
      apply mul_eq_zero_of_right
      by_contra h
      exact hy ⟨_, subset_tsupport b h, kpArchCorrectedPower_projection C _⟩
  exact ⟨⟨⟨f, hf⟩, hs⟩, rfl⟩

end Langlands.KazhdanPatterson
