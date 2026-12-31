import Langlands.Covering.KazhdanPatterson.KPCompactGramInterpolationStatement
import Langlands.TraceFormula.Ordinary.ArchWeightApproximation
import Langlands.Representation.Archimedean.CompactRepresentativeWeightDensity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory MeasureTheory.Measure Filter
open scoped ComplexConjugate InnerProductSpace
namespace Langlands.KazhdanPatterson
namespace CompactGram
open Langlands.FiniteVectors Langlands.CompactRepresentativeWeights
  Langlands.TraceFormula.Ordinary

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (m : Measure K) [m.IsHaarMeasure] [IsProbabilityMeasure m] {I : Type} [Finite I]

private theorem reproduce (F : I → C(K, ℂ)) :
    ∃ w : C(K, ℂ), FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => fun t => w (k⁻¹ * t))) ∧
      ∀ i, (∫ k, w k * F i k ∂m) = F i 1 := by
  classical
  let P : I → C(K × Unit, ℂ) := fun i => ⟨fun x => F i x.1, (F i).continuous.comp continuous_fst⟩
  let E : (I → C(Unit, ℂ)) → I → ℂ := fun p i => p i ()
  have he : Continuous E := continuous_pi fun i => (show Continuous (fun p : C(Unit, ℂ) => p ()) from continuous_eval_const ()).comp (continuous_apply i)
  have hc := Arch.mem_closure_kernelAverage m P 1
    (Langlands.Archimedean.dense_finiteWeights_of_compactGroup m)
  have ht := image_closure_subset_closure_image he ⟨_,hc,rfl⟩
  let W := (finiteWeights (K := K)).toSubalgebra.toSubmodule
  have hi (a : C(K, ℂ)) (i) : Integrable (fun k => a k * F i k) m :=
    (a.continuous.mul (F i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : W →ₗ[ℂ] (I → ℂ) := {
    toFun := fun a i => ∫ k, a.val k * F i k ∂m
    map_add' := by
      intro a b
      funext i
      change (∫ k, (a.val k + b.val k) * F i k ∂m) = _
      simp_rw [add_mul]
      exact integral_add (hi a.val i) (hi b.val i)
    map_smul' := by
      intro c a
      funext i
      change (∫ k, c * a.val k * F i k ∂m) = c * ∫ k, a.val k * F i k ∂m
      simp only [mul_assoc, integral_const_mul] }
  have hm : (fun i => F i 1) ∈ LinearMap.range L := by
    refine closure_minimal ?_ (LinearMap.range L).closed_of_finiteDimensional ht
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  obtain ⟨w,hw⟩ := hm
  refine ⟨w.val, ?_, fun i => congrFun hw i⟩
  let T : C(K, ℂ) →ₗ[ℂ] (K → ℂ) := ContinuousMap.coeFnLinearMap ℂ
  have : Module.Finite ℂ (orbitSpan leftRegular w.val) := w.property
  apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan leftRegular w.val).map T)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact ⟨leftRegular k w.val, action_mem_orbitSpan leftRegular k w.val, rfl⟩

variable [SecondCountableTopology K]
  {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
  {r : K → X → X} (hr : Continuous (Function.uncurry r)) (h1 : ∀ x, r 1 x = x)
  (hp : ∀ k, MeasurePreserving (r k) μ μ)

omit [Group K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K] [m.IsHaarMeasure]
  [T2Space X] [μ.InnerRegularCompactLTTop] in
include hr hp in
private theorem joint : MeasurePreserving (Function.uncurry r) (m.prod μ) μ := by
  refine ⟨hr.measurable, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hr.measurable hS, Measure.prod_apply (hr.measurable hS)]
  change (∫⁻ k, μ ((r k) ⁻¹' S) ∂m) = μ S
  simp_rw [fun k => (hp k).measure_preimage hS.nullMeasurableSet]
  simp

local notation "H" => Lp ℂ 2 μ

omit [IsTopologicalGroup K] [T2Space K] in
include hr hp h1 in
private theorem translate {f : X → ℂ} (hf : MemLp f 2 μ) :
    ∃ u : C(K, H), u 1 = hf.toLp f ∧ ∀ a : C(K, ℂ),
      Integrable (fun k => a k • u k) m ∧
      ((∫ k, a k • u k ∂m : H) : X → ℂ) =ᵐ[μ] fun x => ∫ k, a k * f (r k x) ∂m := by
  let R : C(K × X, X) := ⟨Function.uncurry r,hr⟩
  let u : C(K,H) := ⟨fun k => Lp.compMeasurePreserving (r k) (hp k) (hf.toLp f),
    (continuous_const (y := hf.toLp f)).compMeasurePreservingLp R.curry.continuous hp (by simp)⟩
  have hu (k : K) : (u k : X → ℂ) =ᵐ[μ] f ∘ r k :=
    (Lp.coeFn_compMeasurePreserving (hf.toLp f) (hp k)).trans
      ((hp k).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  refine ⟨u,?_,fun a => ?_⟩
  · apply Lp.ext
    simpa only [Function.comp_def,h1] using (hu 1).trans (show f ∘ r 1 =ᵐ[μ] (hf.toLp f : X → ℂ) by
      simpa only [Function.comp_def,h1] using hf.coeFn_toLp.symm)
  · have hI : Integrable (fun k => a k • u k) m :=
      (a.continuous.smul u.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine ⟨hI,Langlands.Analysis.coeFn_integral_l2_ae_eq (f := fun p => a p.1 * f (r p.1 p.2))
      hI ?_ (Eventually.of_forall fun k => ?_)⟩
    · exact (a.continuous.comp continuous_fst).aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving (joint m hr hp).quasiMeasurePreserving)
    · filter_upwards [Lp.coeFn_smul (a k) (u k), hu k] with x hx hx'
      rw [hx, Pi.smul_apply, hx', smul_eq_mul]
      rfl

end CompactGram
open CompactGram

/-- Interpolate the pairings first in the first argument of the product,
then with the averaged first factors fixed. -/
theorem kpCompactGramInterpolation : KPCompactGramInterpolationStatement := by
  intro K _ _ _ _ _ _ _ _ m _ _ X _ _ _ _ μ _ _ r hr h1 hp I _ f g hf hg average finite
  choose u hu hU using fun i => translate m hr h1 hp (hf i)
  choose v hv hV using fun i => translate m hr h1 hp (hg i)
  let F : I → C(K,ℂ) := fun i => ⟨fun k => inner ℂ (v i 1) (u i k),
    continuous_const.inner (u i).continuous⟩
  obtain ⟨a,ha,ha'⟩ := reproduce m F
  let A (i) := ∫ k, a k • u i k ∂m
  have he (i) : inner ℂ (v i 1) (A i) = inner ℂ (v i 1) (u i 1) := by
    unfold A
    rw [← integral_inner (hU i a).1]
    simp_rw [inner_smul_right]
    exact ha' i
  let G : I → C(K,ℂ) := fun i => ⟨fun k => inner ℂ (A i) (v i k),
    continuous_const.inner (v i).continuous⟩
  obtain ⟨b,hb,hb'⟩ := reproduce m G
  refine ⟨a,b,ha,hb,fun i => ?_⟩
  let B := ∫ k, b k • v i k ∂m
  have hb'' : inner ℂ (A i) B = inner ℂ (A i) (v i 1) := by
    unfold B
    rw [← integral_inner (hV i b).1]
    simp_rw [inner_smul_right]
    exact hb' i
  have he' : inner ℂ B (A i) = inner ℂ ((hg i).toLp _) ((hf i).toLp _) := by
    rw [← inner_conj_symm, hb'', inner_conj_symm, he, hv, hu]
  rw [L2.inner_def, L2.inner_def] at he'
  refine Eq.trans (integral_congr_ae ?_) (he'.trans (integral_congr_ae ?_))
  · filter_upwards [(hU i a).2, (hV i b).2] with x hx hy
    rw [RCLike.inner_apply]
    exact congrArg₂ (· * ·) hx.symm (congrArg (starRingEnd ℂ) hy.symm)
  · filter_upwards [(hf i).coeFn_toLp, (hg i).coeFn_toLp] with x hx hy
    rw [RCLike.inner_apply,hx,hy]

end Langlands.KazhdanPatterson
