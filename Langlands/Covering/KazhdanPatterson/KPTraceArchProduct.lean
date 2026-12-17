import Langlands.Covering.KazhdanPatterson.KPTraceRealizedArchBlock
import Langlands.Covering.KazhdanPatterson.KPArchPowerFactors

/-! # Smooth product kernels for the split complex trace block -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open KTheory NumberField Global Global.ArchimedeanGL Covering.GenuineAutomorphic
open Langlands.Analysis KPArchRadial KPArchRadial.ComplexPlace
open NormalizedTwoCocycle.Extension (inl projection)
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator CompactlySupported Manifold ContDiff
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear (r+1) (placeCompletion K (.inr v))
local notation "A" => InfiniteAdelicGL K (r+1)
local notation "T" => SmoothCompactKernel K (r+1)
local notation "ev" => infiniteCoordinates K (r+1)

/-- Package a product of smooth local factors as a smooth compact kernel. -/
theorem exists_archProductKernel (f : ∀ v : I, (L) v → ℂ) (hs : ∀ v, HasCompactSupport (f v))
    (hf : ∀ v, (fun x : A => f v (ev x v)) ∈ ArchimedeanGL.smoothFunctions K (r+1)) :
    ∃ g : T, ∀ x, g.val.val x = ∏ v, f v (ev x v) := by
  let F := fun y : ∀ v : I, (L) v => ∏ v, f v (y v)
  have : ∀ v : I, T2Space ((L) v) := fun v => (kpTrace_place_topology K (r+1) (.inr v)).1
  have hF : HasCompactSupport F := by
    apply HasCompactSupport.intro (isCompact_univ_pi (s := fun v => tsupport (f v))
      (fun v => (hs v).isCompact))
    intro y hy
    by_contra hn
    exact hy fun v _ => subset_tsupport (f v) (fun h => hn (Finset.prod_eq_zero (Finset.mem_univ v) h))
  have h : F ∘ (ev) ∈ ArchimedeanGL.smoothFunctions K (r+1) :=
    prod_mem_archimedeanSmoothFunctions Finset.univ (fun v x => f v (ev x v)) (fun v _ => hf v)
  exact ⟨⟨⟨_,h⟩,hF.comp_homeomorph (ev).toHomeomorph⟩,fun _ => rfl⟩

namespace KPTraceCoverData
variable [IsTotallyComplex K] {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty}
  {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "B" => fun i => NormalizedTwoCocycle.Extension ((D).localCocycle i)
local notation "E" => fun v : I => B (.inr v)
local notation "H" => GeneralLinear (r+1) ℂ
local notation "hv" => IsTotallyComplex.isComplex
local notation "μₙ" => rootsOfUnity n K

/-- The local section in the coordinates used for `coverTest`. -/
def archTestLift (v : I) : (L) v →* (E) v :=
  (splitEquiv (hv v) C).symm.toMonoidHom.comp (MonoidHom.inr (μₙ) ((L) v))

theorem continuous_archTestLift (v : I) : letI := C.topology
    Continuous (C.archTestLift v) := by
  let := C.topology
  have := C.group
  let e := linearModel (hv v) (r+1)
  let s := (D).localCocycle (.inr v)
  let j := (C.archTestLift v).comp e.symm.toMonoidHom
  have hc : Continuous j := continuous_lift_of_isLocalHomeomorph (C.proj (.inr v))
    (powerMapOpenAtOne_generalLinear (r+1) n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0))
    s.ker_projection_le_center (s.ker_projection_pow n (fun a => Subtype.ext a.property))
    e.symm.toMonoidHom e.symm.continuous j (fun _ => rfl)
  have he : C.archTestLift v = j ∘ e := funext fun a =>
    congrArg (C.archTestLift v) (e.symm_apply_apply a).symm
  rw [he]
  exact hc.comp e.continuous

theorem coverTest_archTestLift (v : I) (f : H → ℂ) (x : (L) v) :
    coverTest (hv v) C f (C.archTestLift v x) = f (linearModel (hv v) (r+1) x) := by
  have he : phase (hv v) C (C.archTestLift v x) = 1 := by
    change C.ε.val⁻¹ ((splitEquiv (hv v) C ((splitEquiv (hv v) C).symm (1,x))).1) = 1
    rw [MulEquiv.apply_symm_apply]
    exact map_one _
  rw [coverTest, he, Units.val_one, one_mul]
  rfl

/-- Assemble the complex test sections on the infinite linear group. -/
def archProductSection : A →* (D).cocycle.Extension :=
  (kpPureArchimedeanSubgroup D).subtype.comp ((kpArchAssembly D).comp
    (MonoidHom.pi fun v : I => (C.archTestLift v).comp (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v))))

theorem continuous_archProductSection : letI := C.topology
    letI := (D).adelicTopology
    Continuous C.archProductSection := by
  let := C.topology
  have := C.group
  let := (D).adelicTopology
  exact continuous_subtype_val.comp ((continuous_kpArchAssembly D C.levels).comp
    (continuous_pi fun v => (C.continuous_archTestLift v).comp
      (Continuous.generalLinearGroup_map (continuous_kpInfiniteAdeleEval v))))

theorem projection_archProductSection (a : A) :
    kpNumberFieldAdelicProjection D (C.archProductSection a) = AdelicGL.ofInfinite K (r+1) a := by
  change kpNumberFieldAdelicProjection D ((D).coverMap (kpArchFamily D
    (fun v => C.archTestLift v (ev a v)))) = _
  apply kpAdelicGL_ext
  rintro (v | v) <;> rw [kpAdelicGLEval_projection_coverMap]
  · rw [kpAdelicGLEval_ofInfinite_inl]; rfl
  · rw [kpAdelicGLEval_ofInfinite_inr]; rfl

variable [Fintype ↥(kpArchimedeanPlaces K)]

theorem archProductPullback (u : ∀ i, B i → ℂ)
    (hu : ∀ v : I, ∀ a y, u (.inr v) (inl ((D).localCocycle (.inr v)) a * y) =
      (C.ε.val⁻¹ a : ℂ) * u (.inr v) y) (g : T)
    (hg : ∀ x, g.val.val x = ∏ v : I, u (.inr v) (C.archTestLift v (ev x v))) :
    C.ArchBlockPullback C.archProductSection u g := by
  intro y z hz
  rw [kpSecondBlock_eq_archAssembly] at hz
  let a := kpArchBlockProjection D y
  let e : I ≃ ↥(kpArchimedeanPlaces K) := Equiv.ofInjective _ Sum.inr_injective
  let t := fun v : I => C.archTestLift v (ev a v)
  have he := kpArchTensor_coefficient D C.ε.val⁻¹ (fun v => u (.inr v)) z
    (kpArchAssembly D t) (kpArchAssembly D (kpArchBlockFamily D y)) hz
  rw [kpArchTensor_assembly D _ _ hu, kpArchTensor_assembly D _ _ hu] at he
  rw [← Equiv.prod_comp e (fun i => u i.val (y i)), hg]
  change (∏ v : I, u (.inr v) (kpArchBlockFamily D y v)) * _ = ∏ v : I, u (.inr v) (t v)
  rw [he, mul_right_comm, ← Units.val_mul, MonoidHom.inv_apply, inv_mul_cancel, Units.val_one, one_mul]

omit [Fintype ↥(kpArchimedeanPlaces K)] in
set_option backward.isDefEq.respectTransparency false in
theorem smooth_archTestLift (v : I) (u : (E) v → ℂ) : letI := C.topology
    kpTraceSmoothAt D (.inr v) u →
    (fun a : A => u (C.archTestLift v (ev a v))) ∈ ArchimedeanGL.smoothFunctions K (r+1) := by
  let := C.topology
  intro hu
  let e := (archimedeanGLCoordinates K (r+1)).symm
  let j := (C.archTestLift v).comp ((Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v)).comp e.toMonoidHom)
  have hc : Continuous j := (C.continuous_archTestLift v).comp
    ((Continuous.generalLinearGroup_map (continuous_kpInfiniteAdeleEval v)).comp e.continuous)
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K (r+1)) 𝓘(ℝ, ℂ) ∞
    (fun x : ArchimedeanGL K (r+1) => u (j x))
  intro x
  obtain ⟨f,hf,he⟩ := hu (j x)
  have hm : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K (r+1)) 𝓘(ℝ, ArchimedeanMatrix K (r+1)) ∞
      (fun y : ArchimedeanGL K (r+1) => x⁻¹ * y) := contMDiff_const.mul contMDiff_id
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K (r+1)) 𝓘(ℝ, ℂ) ∞
    (fun z : ArchimedeanGL K (r+1) => f (e z)) at hf
  apply ((hf.comp hm) x).congr_of_eventuallyEq
  have ht := (hc.comp (continuous_const.mul continuous_id) :
    Continuous fun y => j (x⁻¹ * y)).tendsto x
  simp only [Function.comp_def, inv_mul_cancel, map_one] at ht
  filter_upwards [ht.eventually he] with y hy
  have hy' := hy (e (x⁻¹ * y)) rfl
  rw [← map_mul, mul_inv_cancel_left] at hy'
  exact hy'

/-- A smooth test at each infinite place determines a single compact kernel
on the infinite linear group by restriction along the product section. -/
def ArchProductStatement : Prop :=
  ∀ [Fintype ↥(kpArchimedeanPlaces K)] (f : ∀ i, GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ)
    (u : ∀ i, B i → ℂ), kpTraceLinearArchSmooth f →
    (∀ v : I, HasCompactSupport (f (.inr v))) →
    letI := C.topology
    (∀ v : I, kpTraceInputAt D C.ε.val (.inr v) (u (.inr v))) →
    ∃ g h : T, (∀ a, g.val.val a = ∏ v : I, f (.inr v) (ev a v)) ∧
      (∀ a, h.val.val a = ∏ v : I, u (.inr v) (C.archTestLift v (ev a v))) ∧
      C.ArchBlockPullback C.archProductSection u h

omit [Fintype ↥(kpArchimedeanPlaces K)] in
theorem archProduct : C.ArchProductStatement := by
  intro _ f u hf hs
  let := C.topology
  intro hu
  obtain ⟨g,hg⟩ := exists_archProductKernel (K := K) (r := r) (fun v => f (.inr v)) hs hf
  have hk (v : I) : HasCompactSupport (u (.inr v) ∘ C.archTestLift v) := by
    have : T2Space ((L) v) := (kpTrace_place_topology K (r+1) (.inr v)).1
    apply HasCompactSupport.of_support_subset_isCompact
      ((hu v).2.2.1.isCompact.image (C.proj (.inr v)).continuous)
    intro x hx
    exact ⟨C.archTestLift v x, subset_tsupport _ hx, rfl⟩
  obtain ⟨h,hh⟩ := exists_archProductKernel (K := K) (r := r) (fun v => u (.inr v) ∘ C.archTestLift v)
    hk (fun v => C.smooth_archTestLift v _ (hu v).1)
  exact ⟨g,h,hg,hh,C.archProductPullback u (fun v => (hu v).2.2.2) h hh⟩

end KPTraceCoverData

namespace KPArchRadial.HasArchPowerFactors
variable [IsTotallyComplex K] {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty}
  {c : ℤ} {C : KPTraceCoverData hζ (r+1) c} [Fintype ↥(kpArchimedeanPlaces K)]
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  {μ : Measure (GeneralLinear (r+1) ℂ)} [μ.IsHaarMeasure] {R : NumberField.InfinitePlace K → ℝ} {j : ℕ}
  {f : ∀ i, GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ}
  {u : ∀ i, (C.datum.localCocycle i).Extension → ℂ}

/-- For radial powers, the split kernel retains each local dilation scalar. -/
theorem kernels (h : HasArchPowerFactors C μ R j f u) :
    ∃ g b : T, (∀ a, g.val.val a = archLinearPower μ n R j a) ∧
      (∀ a, b.val.val a = ∏ v : I, ((n : ℂ) ^ (r+1))⁻¹ ^ j *
        compactlySupportedMulConvolutionPowers μ (radialTarget (r+1) (R v)) j
          (linearModel (IsTotallyComplex.isComplex v) (r+1) (ev a v))) ∧
      C.ArchBlockPullback C.archProductSection u b := by
  obtain ⟨g,b,hg,hb,hu⟩ := C.archProduct f u h.linearSmooth (fun v => (h.localTest v).2.1) h.input
  refine ⟨g,b,fun a => (hg a).trans (h.linearTensor a),fun a => (hb a).trans ?_,hu⟩
  apply Finset.prod_congr rfl
  intro v _
  rw [h.2 v, coverPower, KPTraceCoverData.coverTest_archTestLift]

end KPArchRadial.HasArchPowerFactors
end Langlands.KazhdanPatterson
