import Langlands.Endoscopy.Real.ProductRealRotationTraceSmoothing
import Langlands.Endoscopy.Real.ProductRealRotationTraceLocalAverage
import Langlands.Endoscopy.Real.ProductRealRotationTraceIndependence

/-! # Compact truncations of the ordinary character integral -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open RealReductive RealReductive.RealReductiveGroup MeasureTheory Filter Set
open scoped RealReductive _root_.Topology
open EllipticPlanes CM Parameter Weil.Archimedean

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {μ : Measure R.zeroGroup}
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape}
  {F : Frame R 𝔥 P s} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {α : ℤˣ →* MulAut G} (ha : Continuous (α (-1) : G → G))
  (X : F.OrientedClasses.{u,v,w} μ φ) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)

/-- The normalized integral of the smoothed character with translating variable in `K`. -/
def cutoffCharacter (α : ℤˣ →* MulAut G) (X : F.OrientedClasses.{u,v,w} μ φ)
    (h₀ : R.zeroGroup = ⊤) (v : X.out.val.Space) (k : TestFunction R 1)
    (K : Set R.zeroGroup) (y : R.zeroGroup) : ℂ :=
  (∫ g in K, characterKernel α X h₀ k g y ∂μ) / diagonalSchurFactor R μ X.out.val v

variable [μ.IsHaarMeasure] {K : Set R.zeroGroup} (hK : IsCompact K)
  (v : X.out.val.Space) (k : TestFunction R 1)

private theorem continuous_reverse {H : Type*} [TopologicalSpace H] {F : H → H → ℂ}
    (h : Continuous (Function.uncurry F)) : Continuous (Function.uncurry (fun y x => F x y)) :=
  h.comp continuous_swap

include ha hK in
theorem continuous_cutoffCharacter :
    Continuous (cutoffCharacter α X (compact_zeroGroup hc ht) v k K) := by
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have h := continuous_reverse (continuous_characterKernel ha X hc ht k)
  have h₁ := continuous_parametric_integral_of_continuous (μ := μ) h hK
  exact h₁.div_const (diagonalSchurFactor R μ X.out.val v)

include ha hc ht hK in
private theorem integrable_cutoff (f : TestFunction R 1) :
    Integrable (Function.uncurry (fun g y : R.zeroGroup =>
      f.val y * characterKernel α X (compact_zeroGroup hc ht) k g y)) ((μ.restrict K).prod μ) := by
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := R.expChartedSpace
  obtain ⟨hf,hfK,_⟩ := (mem_testFunction R).mp f.property
  have h : Continuous (Function.uncurry (fun g y : R.zeroGroup =>
      f.val y * characterKernel α X (compact_zeroGroup hc ht) k g y)) :=
    (hf.continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_characterKernel ha X hc ht k)
  rw [Measure.restrict_prod_eq_prod_univ]
  refine (h.continuousOn.integrableOn_compact (hK.prod hfK)).of_forall_sdiff_eq_zero
    (hK.measurableSet.prod MeasurableSet.univ) ?_
  rintro ⟨g,y⟩ ⟨hgy,hn⟩
  have hz : f.val y = 0 := by
    by_contra hne
    exact hn ⟨hgy.1,subset_tsupport (fun x : R.zeroGroup => f.val x) hne⟩
  exact mul_eq_zero_of_left hz _

include hc ht hK in
theorem slicePairing_cutoffCharacter (f : TestFunction R 1) :
    slicePairing μ (cutoffCharacter α X (compact_zeroGroup hc ht) v k K) f =
      (∫ g in K, traceKernel ha X f k g ∂μ) / diagonalSchurFactor R μ X.out.val v := by
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have hi := integrable_cutoff ha X hc ht hK k f
  have ht' := fun g => (traceKernel_character ha X hc ht f k g).2
  unfold slicePairing cutoffCharacter
  simp_rw [ht',mul_div_assoc',← integral_const_mul,integral_div]
  rw [integral_integral_swap hi]

variable (V : UnitaryLift α X.out.val) {x : X.out.val.Space} (hx : x ≠ 0)

include V hx hc ht in
private theorem traceAverage_swap (f : TestFunction R 1) :
    traceAverage ha X x k f = traceAverage ha X x f k := by
  rw [traceAverage_eq ha X V hc ht hx,traceProduct,traceProduct,mul_comm]

include V hx in
theorem tendsto_slicePairing_cutoffCharacter (L : CompactExhaustion R.zeroGroup)
    (f : TestFunction R 1) :
    Tendsto (fun n => slicePairing μ (cutoffCharacter α X (compact_zeroGroup hc ht) x k (L n)) f)
      atTop (𝓝 (traceAverage ha X x k f)) := by
  have : T2Space G := R.t2Space
  have hi := (traceKernel_integral ha X V hc ht hx f k).2.1
  have h := tendsto_setIntegral_of_monotone (fun n => (L.isCompact n).measurableSet)
    L.subset hi.integrableOn
  rw [L.iUnion_eq,setIntegral_univ] at h
  rw [traceAverage_swap ha X hc ht k V hx f]
  simp_rw [fun n => slicePairing_cutoffCharacter ha X hc ht (L.isCompact n) x k f]
  exact h.div_const _

include V hx in
theorem traceAverage_compact [CompactSpace R.zeroGroup] (f : TestFunction R 1) :
    traceAverage ha X x k f = slicePairing μ
      (cutoffCharacter α X (compact_zeroGroup hc ht) x k univ) f := by
  rw [traceAverage_swap ha X hc ht k V hx f,
    slicePairing_cutoffCharacter ha X hc ht isCompact_univ,setIntegral_univ]
  rfl

include V hx hc ht in
theorem hasSliceDensity_traceAverage_of_compact [CompactSpace R.zeroGroup] :
    HasSliceDensity μ (traceAverage ha X x k) := by
  refine ⟨cutoffCharacter α X (compact_zeroGroup hc ht) x k univ, fun f => ⟨?_,
    traceAverage_compact ha X hc ht k V hx f⟩⟩
  exact integrable_sliceTest (continuous_cutoffCharacter ha X hc ht isCompact_univ x k).continuousOn
    (show f ∈ sliceTests univ from subset_univ _)

include hc ht in
theorem exists_orientedTrace_one : ∃ t, orientedTrace X V (-1) t = 1 := by
  obtain ⟨t,ht'⟩ := exists_orientedTrace_ne_zero hc ht X V (-1)
  let T := traceFunctional X V (-1)
  refine ⟨(T t)⁻¹ • t,?_⟩
  change T ((T t)⁻¹ • t) = 1
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (show T t ≠ 0 from ht')]

include hx ha in
theorem tendsto_orientedTrace_cutoffCharacter (hk : orientedTrace X V (-1) k = 1)
    (L : CompactExhaustion R.zeroGroup) (f : TestFunction R 1) :
    Tendsto (fun n => slicePairing μ (cutoffCharacter α X (compact_zeroGroup hc ht) x k (L n)) f)
      atTop (𝓝 (orientedTrace X V (-1) f)) := by
  have h := tendsto_slicePairing_cutoffCharacter ha X hc ht k V hx L f
  rwa [traceAverage_eq ha X V hc ht hx,traceProduct,hk,one_mul] at h

include ha hc ht in
theorem exists_continuous_orientedTrace_of_compact [CompactSpace R.zeroGroup] :
    ∃ b : R.zeroGroup → ℂ, Continuous b ∧ ∀ f : TestFunction R 1,
      TraceIntegral μ (fun y : R.zeroGroup => f.val y * b y) (orientedTrace X V (-1) f) := by
  let : Nontrivial X.out.val.Space := (oriented_discreteTerm X).irreducible.1
  obtain ⟨x,hx⟩ := exists_ne (0 : X.out.val.Space)
  obtain ⟨t,ht'⟩ := exists_orientedTrace_one X hc ht V
  have hb := continuous_cutoffCharacter ha X hc ht isCompact_univ x t
  refine ⟨_,hb,fun f => ⟨integrable_sliceTest hb.continuousOn
    (show f ∈ sliceTests univ from subset_univ _),?_⟩⟩
  have h := traceAverage_compact ha X hc ht t V hx f
  rwa [traceAverage_eq ha X V hc ht hx,traceProduct,ht',one_mul] at h

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
