import Langlands.Covering.KazhdanPatterson.KPRankTwoCoverScalarKernel
import Langlands.Global.AdelicFiniteVolumeProof

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal Classical
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open GeneralLinear (scalar)
open Filter
open scoped _root_.Topology

section Fibres
variable {K : Type} [Field K] {n : ℕ} [NeZero n]

/-- Sum over the full preimage of a finite scalar support under the power map. -/
theorem sum_scalarPowerFibres (hζ : (primitiveRoots n K).Nonempty) (A B : Finset Kˣ)
    (hm : ∀ b : Kˣ, b ∈ A ↔ b ^ n ∈ B) (f : Kˣ → ℂ) :
    (∑ b ∈ A, f (b ^ n)) = (n : ℂ) * ∑ a ∈ B with (∃ b : Kˣ, b ^ n = a), f a := by
  let : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  have h : ∀ b ∈ A, (fun b : Kˣ => b ^ n) b ∈ B := fun b => (hm b).mp
  rw [← Finset.sum_fiberwise_of_maps_to' h f, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases hp : ∃ b : Kˣ, b ^ n = a
  · rw [ite_eq_left hp]
    obtain ⟨b,rfl⟩ := hp
    have he : (A.filter fun c => c ^ n = b ^ n) =
        Finset.univ.image (fun z : rootsOfUnity n K => z.val * b) := by
      ext c
      rw [Finset.mem_filter,hm,and_iff_right_of_imp (fun e => e.symm ▸ ha),Finset.mem_image]
      constructor
      · intro hcb
        exact ⟨⟨c / b,(mem_rootsOfUnity ..).mpr (by rw [div_pow, hcb, div_self'])⟩,
          Finset.mem_univ _,div_mul_cancel _ _⟩
      · rintro ⟨z,_,rfl⟩
        rw [mul_pow,(mem_rootsOfUnity ..).mp z.property,one_mul]
    have hi : Function.Injective (fun z : rootsOfUnity n K => z.val * b) :=
      fun _ _ h => Subtype.ext (mul_right_cancel h)
    rw [he, Finset.sum_const, Finset.card_image_of_injective _ hi, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec).card_rootsOfUnity,
      nsmul_eq_mul]
  · have he : (A.filter fun c => c ^ n = a) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun c hc => hp ⟨c,(Finset.mem_filter.mp hc).2⟩
    rw [he,Finset.sum_empty,ite_eq_right hp,mul_zero]

end Fibres

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero 1
local notation "p" => kpSplitCentreQuotientProjection D hr
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "σ" => C.rationalLift
local notation "N" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "Y" => LeftQuotient Δ
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (N) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K 2
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr
local notation "τ" => (q).comp σ
local notation "R" => kpTraceNormOneEmbedding K 2
open NormalizedTwoCocycle.Extension (inl projection)
local notation "ν₀" => ordinaryPeriodMeasure K 1
local notation "G₀" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
private local instance : IsAffine (G₀).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G₀).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _

variable (K) in
theorem finite_ordinaryPeriodMeasure : IsFiniteMeasure (ordinaryPeriodMeasure K 1) := by
  let := AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive
    K (G₀) (isConnectedReductive_generalLinear K (Fin 2))
  unfold ordinaryPeriodMeasure
  apply Measure.isFiniteMeasure_map

variable (F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ))
  (u : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ))
local notation "A₀" => scalarIndices (ordinaryClasses K F)
local notation "B₀" => scalarIndices (coveringClasses C u)
local notation "O" => rationalClassPeriod Δ R ν₀

/-- Ordinary scalar part of the singular period on the given window. -/
def ordinaryScalarPeriod (A : Set Y) : ℂ := ∑ b ∈ A₀, O F A (scalarClass b)

/-- Covering scalar part of the singular period on the given window. -/
def coverScalarPeriod (A : Set Y) : ℂ := ∑ a ∈ B₀, coveringClassPeriod C u A (scalarClass a)

/-- Exact scalar comparison on every window after restricting the covering side to powers. -/
theorem ordinaryScalarPeriod_eq (hv : ∀ b : Kˣ, u (τ (scalar (b ^ n))) = F (R (scalar b)))
    (A : Set Y) : ordinaryScalarPeriod F A =
      (n : ℂ) * ∑ a ∈ B₀ with (∃ b : Kˣ, b ^ n = a), coveringClassPeriod C u A (scalarClass a) := by
  have hm : ∀ b : Kˣ, b ∈ A₀ ↔ b ^ n ∈ B₀ := by
    intro b
    rw [mem_ordinary_scalarIndices,mem_cover_scalarIndices_power,hv]
  refine Eq.trans ?_ (sum_scalarPowerFibres hζ A₀ B₀ hm (fun a => coveringClassPeriod C u A (scalarClass a)))
  refine Finset.sum_congr rfl fun b _ => ?_
  change O F A (scalarClass b) = ∫ y in A, coverScalarKernel C u (b ^ n) y ∂ν₀
  simp only [rationalClassPeriod_scalar,coverScalarKernel_power,hv,setIntegral_const]

/-- A scalar period on the covering side converges to its integral on the whole quotient. -/
theorem tendsto_coverScalarClassPeriod (a : Kˣ) {ι₀ : Type*} {l : Filter ι₀} [l.IsCountablyGenerated]
    {B : ι₀ → Set Y} (hc : ∀ i, IsCompact (B i)) (he : ∀ y, ∀ᶠ i in l, y ∈ B i) :
    Tendsto (fun i => coveringClassPeriod C u (B i) (scalarClass a)) l
      (𝓝 (∫ y, coverScalarKernel C u a y ∂ν₀)) := by
  let := finite_ordinaryPeriodMeasure K
  let : T1Space (N) := T2Space.t1Space
  let := leftQuotient_t2Space Δ Subgroup.isClosed_of_discreteTopology
  have h := continuous_coverScalarKernel C u a
  have hi : Integrable (coverScalarKernel C u a) (ν₀) := by
    refine (integrable_const ‖u.toBoundedContinuousFunction‖).mono' h.aestronglyMeasurable ?_
    filter_upwards with y
    obtain ⟨g,rfl⟩ := show ∃ g, leftQuotientMap Δ g = y from Quotient.exists_rep y
    rw [coverScalarKernel_mk]
    exact u.toBoundedContinuousFunction.norm_coe_le_norm _
  change Tendsto (fun i => ∫ y in B i, coverScalarKernel C u a y ∂ν₀) _ _
  simp_rw [← integral_indicator (hc _).measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖coverScalarKernel C u a y‖)
    (Eventually.of_forall fun i => (h.measurable.indicator (hc i).measurableSet).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall fun y => ?_) hi.norm
    (Eventually.of_forall fun y => tendsto_const_nhds.congr' ?_)
  · by_cases hy : y ∈ B i
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy,norm_zero]
      exact norm_nonneg _
  · filter_upwards [he y] with i hy
    exact (Set.indicator_of_mem hy _).symm

variable {ι₀ : Type*} {l : Filter ι₀} [l.IsCountablyGenerated] {B : ι₀ → Set (LeftQuotient
    (adelicDeterminantNormOneRational K 2))}

/-- The entire covering scalar sum has a finite limit independently of matching. -/
theorem tendsto_coverScalarPeriod (hc : ∀ i, IsCompact (B i)) (he : ∀ y, ∀ᶠ i in l, y ∈ B i) :
    Tendsto (fun i => coverScalarPeriod C u (B i)) l
      (𝓝 (∑ a ∈ B₀, ∫ y, coverScalarKernel C u a y ∂ν₀)) := by
  exact tendsto_finsetSum _ (fun a _ => tendsto_coverScalarClassPeriod C u a hc he)

/-- Matched scalar values give cancellation in the limit, including the nonpower scalars. -/
theorem tendsto_scalarPeriodDifference (hv : ∀ b : Kˣ, u (τ (scalar (b ^ n))) = F (R (scalar b)))
    (hu : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε u)
    (hν : ∀ t, MeasurePreserving (rightTranslate Δ t) (ν₀) (ν₀))
    (hc : ∀ i, IsCompact (B i)) (he : ∀ y, ∀ᶠ i in l, y ∈ B i) :
    Tendsto (fun i => ordinaryScalarPeriod F (B i) - n * coverScalarPeriod C u (B i)) l (𝓝 0) := by
  let L := (B₀).filter fun a => ∃ b : Kˣ, b ^ n = a
  have ht : Tendsto (fun i => ∑ a ∈ L, coveringClassPeriod C u (B i) (scalarClass a)) l
      (𝓝 (∑ a ∈ L, ∫ y, coverScalarKernel C u a y ∂ν₀)) := by
    exact tendsto_finsetSum _ (fun a _ => tendsto_coverScalarClassPeriod C u a hc he)
  have hz : (∑ a ∈ L, ∫ y, coverScalarKernel C u a y ∂ν₀) =
      ∑ a ∈ B₀, ∫ y, coverScalarKernel C u a y ∂ν₀ := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hn => ?_
    exact integral_coverScalarKernel_nonpower C hν a (fun h => hn (Finset.mem_filter.mpr ⟨ha,h⟩)) u hu
  rw [hz] at ht
  have h := (ht.const_mul (n : ℂ)).sub ((tendsto_coverScalarPeriod C u hc he).const_mul (n : ℂ))
  rw [sub_self] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [L]
  rw [ordinaryScalarPeriod_eq C F u hv]

end Langlands.KazhdanPatterson.RankTwoMoments
