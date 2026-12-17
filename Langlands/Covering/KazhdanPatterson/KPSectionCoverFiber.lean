import Langlands.Covering.KazhdanPatterson.KPSectionFiberSum
import Langlands.Covering.KazhdanPatterson.KPArchAdelicAssembly
import Langlands.Covering.KazhdanPatterson.KPArchPowerFactors
import Langlands.Covering.KazhdanPatterson.KPTraceSmoothTensor

/-! # Smooth adelic cover tests from finite fiber sums -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Filter Global GeneralLinear RealReductive _root_.Topology
open Covering.CentralCover Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open _root_.MeasureTheory _root_.MeasureTheory.Measure
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "I" => NumberField.InfinitePlace K
section Cover
variable {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (ho : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hp : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
local notation "p" => kpNumberFieldAdelicProjection D
local notation "E" => D.cocycle.Extension
local notation "T" => kpPureArchimedeanSubgroup D
local notation "B" => kpFiniteAdelicCover D
local notation "Y" => fun v : I => (D.localCocycle (.inr v)).Extension

/-- Smooth slices on the purely archimedean subgroup, in linear coordinates. -/
def HasPureSlices (f : T → ℂ) : Prop :=
  letI := D.adelicTopology
  ∀ a, ∃ h ∈ ArchimedeanGL.smoothFunctions K r, ∀ᶠ y in 𝓝 (1 : T),
    ∀ x : InfiniteAdelicGL K r, p y.val = AdelicGL.ofInfinite K r x → f (a*y) = h x

variable [Finite A]

include ho hp in
theorem hasPureSlices_of_assembly (f : T → ℂ) (u : ∀ v : I, (Y) v → ℂ)
    (he : ∀ a, f (kpArchAssembly D a) = ∏ v, u v (a v))
    (hs : ∀ v : I, kpTraceSmoothAt D (.inr v) (u v)) : HasPureSlices D f := by
  let := D.adelicTopology
  intro a
  obtain ⟨b,rfl⟩ := kpArchAssembly_surjective D a
  choose h hh hev using fun v => hs v (b v)
  refine ⟨fun x => ∏ v, h v x,prod_mem_archimedeanSmoothFunctions Finset.univ h
    (fun v _ => hh v),?_⟩
  let U := {z : ∀ v : I, (Y) v | ∀ v, ∀ x : InfiniteAdelicGL K r,
    projection (D.localCocycle (.inr v)) (z v) = Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x →
    u v (b v * z v) = h v x}
  have hU : U ∈ 𝓝 1 := eventually_all.mpr fun v =>
    ((continuous_apply v).tendsto (1 : ∀ v : I, (Y) v)).eventually (hev v)
  have hV : kpArchAssembly D '' U ∈ 𝓝 1 := by
    simpa only [map_one] using (isOpenQuotientMap_kpArchAssembly D ho hp).isOpenMap.image_mem_nhds hU
  filter_upwards [hV]
  rintro _ ⟨z,hz,rfl⟩ x hx
  rw [← map_mul,he]
  refine Finset.prod_congr rfl fun v _ => hz v x ?_
  rw [← kpAdelicGLEval_ofInfinite_inr,← hx,kpAdelicGLEval_kpNumberFieldAdelicProjection,
    kpArchAssembly_right]
  rfl

local notation "q" => coverAssembly D ho hp

theorem coverAssembly_finite_ker : letI := D.adelicTopology
    Finite ((q).hom.ker) := by
  let := D.adelicTopology
  have hc := finiteProjection_cover D ho hp
  have := hc.finite_ker.to_subtype
  have hm (z : (q).hom.ker) : z.val.2 ∈ (finiteProjection D).ker := by
    have h := coverProduct_split D z.val.1 z.val.2
    change AdelicGL.split K r (p ((q).hom z.val)) = _ at h
    rw [MonoidHom.mem_ker.mp z.property,map_one,map_one] at h
    exact (congrArg Prod.snd h).symm
  apply Finite.of_injective (fun z : (q).hom.ker => (⟨z.val.2,hm z⟩ : (finiteProjection D).ker))
  intro z w hzw
  have he : z.val.2 = w.val.2 := congrArg Subtype.val hzw
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) he)
  have hz : z.val.1.val * z.val.2.val = 1 := z.property
  have hw : w.val.1.val * w.val.2.val = 1 := w.property
  rw [he] at hz
  exact mul_right_cancel (hz.trans hw.symm)

theorem coverFiber_test {f : T → ℂ} {g : B → ℂ} (hs : HasPureSlices D f) :
    letI := D.adelicTopology
    ∀ [Fintype (q).hom.ker], Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g →
    (∀ᶠ b in 𝓝 (1 : B), ∀ t, g (t*b) = g t) →
    IsCoverTestFunction (kpCoverProjection D) ((q).fiberSum f g) := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup ho
  have := Global.adelicGL_t2Space K r
  have := (adelicProjection_cover D ho hp).t2Space
  intro _ hf hfc hg hgc hu
  apply kpTrace_test_of_smooth _ ((q).fiberSum_compact hfc hgc)
  apply isSmoothFunction_of_generalLinear _ ((q).fiberSum_continuous hf hg)
  · rw [generalLinearMatrixProjection_kpCoverProjection]
    intro e
    obtain ⟨⟨a,b⟩,rfl⟩ := (q).onto e
    choose H hH hev using fun i : (q).hom.ker => hs (i.val.1 * a)
    refine ⟨⟨∑ i : (q).hom.ker, g (i.val.2 * b) • H i,Submodule.sum_mem _
      (fun i _ => Submodule.smul_mem _ _ (hH i))⟩,?_⟩
    have he := eventually_all.mpr hev
    rw [Filter.Eventually,nhds_subtype,mem_comap] at he
    obtain ⟨S,hS,hh⟩ := he
    filter_upwards [show S ∈ 𝓝 (1 : E) from hS] with y hy x hx
    have hym : y ∈ T := by
      change AdelicGL.finite K r (p y) = 1
      rw [hx,AdelicGL.finite_ofInfinite]
    let z : T := ⟨y,hym⟩
    have hzy : y = (q).hom (z,1) := (coverAssembly_arch D ho hp z).symm
    rw [hzy,← map_mul,(q).fiberSum_apply]
    simp only [Prod.fst_mul,Prod.snd_mul,mul_one,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,hh (a := z) hy i x hx,mul_comm]
  · rw [generalLinearMatrixProjection_kpCoverProjection]
    rw [Filter.Eventually,nhds_subtype,mem_comap] at hu
    obtain ⟨S,hS,hh⟩ := hu
    filter_upwards [show S ∈ 𝓝 (1 : E) from hS] with y hy hym e
    let z : B := ⟨y,hym⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := (q).onto e
    have hzy : y = (q).hom (1,z) := (coverAssembly_finite D ho hp z).symm
    rw [hzy,← map_mul,(q).fiberSum_apply,(q).fiberSum_apply]
    simp only [Prod.fst_mul,Prod.snd_mul,mul_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,hh (a := z) hy]
end Cover

open ComplexPlace
variable [IsTotallyComplex K] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ r c)
  [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
  (μ : Measure (GeneralLinear r ℂ)) [IsHaarMeasure μ]

theorem archCoverPower_slices (R : I → ℝ) (j : ℕ) : letI := C.topology
    HasPureSlices C.datum (archCoverPower C μ R j) := by
  let := C.topology
  have := C.group
  exact hasPureSlices_of_assembly C.datum C.levels C.proj _
    (fun v => coverPower (IsTotallyComplex.isComplex v) C μ (R v) j)
    (archCoverPower_assembly C μ R j) (fun v => (coverPower_input (IsTotallyComplex.isComplex v)
      C μ (R v) j).1)

end Langlands.KazhdanPatterson.KPArchRadial
