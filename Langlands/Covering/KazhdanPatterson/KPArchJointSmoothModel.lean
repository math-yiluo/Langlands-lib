import Langlands.Covering.KazhdanPatterson.KPArchMixedRoot

/-! # Smooth local expressions for the joint transfer on the archimedean cover -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
open scoped Classical ContDiff Manifold Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global Global.ArchimedeanGL Filter _root_.Topology
open _root_.MeasureTheory
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "A" => ArchimedeanGL K 2
local notation "J" => 𝓘(ℝ, ArchimedeanMatrix K 2)
local notation "e" => archimedeanGLCoordinates K 2
local notation "Z" => kpPureArchimedeanSubgroup C.datum
local notation "E" => fun v : I => (C.datum.localCocycle (.inr v)).Extension
local notation "B" => (∀ v : I, (E) v)
local notation "a" => kpArchAssembly C.datum
local notation "q" => ((e) ∘ kpPureArchimedeanProjection C.datum)
private local instance (j : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle j).Extension := C.topology j
private local instance (j : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle j).Extension := C.group j
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology

variable (C) in
/-- Local smooth expressions in the projected mixed matrix on the pure cover. -/
def HasSmoothMixedModel (u : Z → ℂ) : Prop :=
  ∀ z : Z, ∃ F : A → ℂ, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ F (q z) ∧
    ∀ᶠ y in 𝓝 z, u y = F (q y)

private theorem mixedTuple_assembly (x : B) (v : I) :
    mixedTuple K (q (a x)) v = (x v).right := by
  change jointCoordinates K ((e).symm (e _)) v = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

private theorem local_weight {𝕜 : Type} [RCLike 𝕜] (P : ArchimedeanPlaceModel K 𝕜)
    {T : MatchingOperator P.place C he} (h : RadialModel P T) (x : B) :
    ∃ F : A → ℂ, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ F (q (a x)) ∧
      ∀ᶠ y in 𝓝 x, T.weight (y P.place) = F (q (a y)) := by
  obtain ⟨F,hF,hEq⟩ := h.2 (x P.place)
  have hp (y : B) : readPlace P (q (a y)) = modelIso P (y P.place).right := by
    rw [← modelIso_mixedTuple, mixedTuple_assembly]
  refine ⟨F ∘ readPlace P, ContMDiffAt.comp _ ?_ (smooth_readPlace P _), ?_⟩
  · rw [hp]; exact hF
  · filter_upwards [(continuous_apply P.place).continuousAt.eventually hEq] with y hy
    rw [Function.comp_apply, hp]
    exact hy

private theorem smooth_product (z : A) (F : I → A → ℂ)
    (hF : ∀ v, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (F v) z) (s : Finset I) :
    ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun g => ∏ v ∈ s, F v g) z := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contMDiffAt_const
  | insert v s hv ih =>
    simp only [Finset.prod_insert hv]
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt ((hF v).prodMk_space ih)

variable (T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he)
  (hT : ∀ v, HasRadialModel (T v))

include hT in
theorem smoothMixedModel_jointTransfer
    {f : (∀ v : I, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ}
    (hf : IsJointSphericalTest f) (hs : ContMDiff J 𝓘(ℝ, ℂ) ∞ (f ∘ mixedTuple K)) :
    HasSmoothMixedModel C (jointTransfer T f) := by
  intro z
  obtain ⟨x,rfl⟩ := kpArchAssembly_surjective C.datum z
  have hw (v : I) : ∃ F : A → ℂ, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ F (q (a x)) ∧
      ∀ᶠ y in 𝓝 x, (T v).weight (y v) = F (q (a y)) := by
    rcases v.isReal_or_isComplex with hv | hv
    · exact local_weight (.ofIsReal hv) ((hT v).1 hv) x
    · exact local_weight (.ofIsComplex hv) ((hT v).2 hv) x
  choose F hF hEq using hw
  refine ⟨fun g => (∏ v, F v g) * f (mixedTuple K (mixedRoot n g)), ?_, ?_⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt
      ((smooth_product _ F hF Finset.univ).prodMk_space ((hs.comp (smooth_mixedRoot (NeZero.pos n))) _))
  · rw [← (isOpenQuotientMap_kpArchAssembly C.datum C.levels C.proj).map_nhds_eq x,
      Filter.eventually_map]
    filter_upwards [eventually_all.mpr hEq] with y hy
    rw [jointTransfer_assembly, ← eval_mixedRoot T hT hf]
    simp_rw [mixedTuple_assembly, hy]

variable {𝕜 : Type} [RCLike 𝕜] {P : ArchimedeanPlaceModel K 𝕜}
  [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
  (s : KPSplitPair K)

theorem SignedTransferData.smoothMixedModel (d : SignedTransferData P C he)
    (hd : ∀ v, HasRadialModel (d.T v)) : HasSmoothMixedModel C (d.kernel μ s) := by
  apply smoothMixedModel_jointTransfer d.T hd (signedJointSource_spherical P μ s)
  change ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun g : A => signedJointSource P μ s (jointCoordinates K ((e).symm g)))
  simp_rw [signedJointSource_coordinates]
  exact (fullAverage (signedKernel P μ s)).val.property

end Langlands.KazhdanPatterson.KPArchRadial
