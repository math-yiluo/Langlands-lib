import Langlands.Stabilization.Local.WeightedReal.PerturbationContinuity
import Langlands.Analysis.CompactTestCompleteness
import Langlands.LinearAlgebra.GMFamilySplittingDisplacement
import Langlands.GroupScheme.Rational.PointTopology
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # Compact chart estimates for real perturbation limits -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open MeasureTheory Filter Set TopologicalSpace Langlands.Analysis ManifoldTestFunction
open scoped Manifold ContDiff Topology Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Local.WeightedReal

section CompactTests

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

local notation "I" => 𝓘(ℝ, V)
local notation "Tests" => ManifoldTestFunction I Y

private def HasLocalEstimate (K : Set Y) (P : Tests → ℂ) : Prop :=
  ∃ (T : Tests →ₗ[ℂ] ℂ) (C : ℝ), 0 ≤ C ∧
    (∀ f : Tests, tsupport f.val ⊆ K → T f = P f) ∧
    ∀ (f : Tests) (B : ℝ), 0 ≤ B → (∀ y, ‖f.val y‖ ≤ B) → ‖T f‖ ≤ C * B

omit [FiniteDimensional ℝ V] [SecondCountableTopology Y] in
private theorem continuous_chart_of_zero_bound (x : Y) (L : Compacts V)
    (hL : (L : Set V) ⊆ (extChartAt I x).target)
    (T : Tests →ₗ[ℂ] ℂ) (C : ℝ)
    (hT : ∀ (f : Tests) (B : ℝ), 0 ≤ B → (∀ y, ‖f.val y‖ ≤ B) → ‖T f‖ ≤ C * B) :
    Continuous (T.comp (ofChartTest I x L hL)) := by
  let p := ContDiffMapSupportedIn.seminorm ℂ V ℂ ⊤ L
  refine WithSeminorms.continuous_of_isBounded
    (ContDiffMapSupportedIn.withSeminorms ℂ V ℂ ⊤ L) (norm_withSeminorms ℂ ℂ)
    (T.comp (ofChartTest I x L hL)) (.of_real fun _ ↦ ⟨{0}, C, fun g ↦ ?_⟩)
  change ‖T (ofChartTest I x L hL g)‖ ≤ C * ({0} : Finset ℕ).sup p g
  rw [Finset.sup_singleton]
  refine hT _ _ (apply_nonneg _ _) fun y => ?_
  rw [ofChartTest_apply]
  by_cases hy : y ∈ (extChartAt I x).source
  · rw [indicator_of_mem hy]
    exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ
  · rw [indicator_of_notMem hy, norm_zero]
    exact apply_nonneg _ _

variable {ι : Type} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]

omit [FiniteDimensional ℝ V] [SecondCountableTopology Y] in
set_option maxHeartbeats 800000 in
private theorem continuous_chart_limit {P : ι → Tests → ℂ} (J : Tests →ₗ[ℂ] ℂ)
    (hlim : ∀ f : Tests, Tendsto (fun u => P u f) l (𝓝 (J f)))
    (hlocal : ∀ K : Set Y, IsCompact K → ∀ᶠ u in l, HasLocalEstimate (V := V) K (P u))
    (x : Y) (L : Compacts V) (hL : (L : Set V) ⊆ (extChartAt I x).target) :
    Continuous (J.comp (ofChartTest I x L hL)) := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto l
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (hu.eventually (hlocal _ (isCompact_chartTestSupport I x L hL)))
  have hgood (n : ℕ) := hm (n + m) (Nat.le_add_left _ _)
  unfold HasLocalEstimate at hgood
  choose T C hC he hb using hgood
  let F (n : ℕ) : 𝓓_{L}(V, ℂ) →L[ℂ] ℂ :=
    ⟨(T n).comp (ofChartTest I x L hL), continuous_chart_of_zero_bound x L hL _ _ (hb n)⟩
  have hconv (g : 𝓓_{L}(V, ℂ)) :
      Tendsto (fun n => F n g) atTop (𝓝 (J (ofChartTest I x L hL g))) := by
    refine ((hlim _).comp (hu.comp (tendsto_add_atTop_nat m))).congr' ?_
    exact Eventually.of_forall fun n => (he n _ (tsupport_ofChartTest_subset I x L hL g)).symm
  let : BaireSpace 𝓓_{L}(V, ℂ) := baireSpace_compactSmoothTests L
  have hpoint (g : 𝓓_{L}(V, ℂ)) : Bornology.IsVonNBounded ℂ (range (fun n => F n g)) := by
    apply NormedSpace.isVonNBounded_of_isBounded
    exact Metric.isBounded_range_of_tendsto _ (hconv g)
  have hpi : Tendsto (fun n g => F n g) atTop (𝓝 (J.comp (ofChartTest I x L hL) : _ → ℂ)) :=
    tendsto_pi_nhds.mpr hconv
  exact hpi.continuous_of_equicontinuous
    (PolynormableSpace.banach_steinhaus (𝓕 := F) hpoint).equicontinuous

omit [FiniteDimensional ℝ V] [SecondCountableTopology Y] in
set_option maxHeartbeats 800000 in
private theorem distribution_limit {P : ι → Tests → ℂ} {J : Tests → ℂ}
    (hlim : ∀ f : Tests, Tendsto (fun u => P u f) l (𝓝 (J f)))
    (hlocal : ∀ K : Set Y, IsCompact K → ∀ᶠ u in l, HasLocalEstimate (V := V) K (P u)) :
    letI := testTopology V Y
    Continuous J ∧ ∃ D : Tests →ₗ[ℂ] ℂ, (∀ f, D f = J f) ∧ IsDistribution D := by
  let D : Tests →ₗ[ℂ] ℂ := {
    toFun := J
    map_add' := by
      intro f g
      refine tendsto_nhds_unique_of_eventuallyEq (hlim (f + g)) ((hlim f).add (hlim g)) ?_
      filter_upwards [hlocal _ (((f + g).property.2.union f.property.2).union g.property.2)]
        with u h
      obtain ⟨T, _, _, he, _⟩ := h
      rw [← he (f + g) (subset_union_left.trans subset_union_left),
          ← he f (subset_union_right.trans subset_union_left), ← he g subset_union_right, map_add]
    map_smul' := by
      intro c f
      refine tendsto_nhds_unique_of_eventuallyEq (hlim (c • f))
        (tendsto_const_nhds.smul (hlim f)) ?_
      filter_upwards [hlocal _ ((c • f).property.2.union f.property.2)] with u h
      obtain ⟨T, _, _, he, _⟩ := h
      rw [← he (c • f) subset_union_left, ← he f subset_union_right, map_smul]
      rfl }
  have hD : IsDistribution D := by
    intro x L hL hTarget
    let K : Compacts V := ⟨L, hL⟩
    let Q := D.comp (ofChartTest I x K hTarget)
    have hQ : Continuous Q := continuous_chart_limit D hlim hlocal x K hTarget
    obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous
      (ContDiffMapSupportedIn.withSeminorms ℂ V ℂ ⊤ K) ((normSeminorm ℂ ℂ).comp Q) hQ.norm
    refine ⟨s.sup id, C, C.2, fun f hf => ?_⟩
    let g := toChartTest I x K hTarget f hf
    have he : Q g = D f := congrArg D (ofChartTest_toChartTest I x K hTarget f hf)
    rw [← he]
    have hn := fun j => chartDerivativeSup_nonneg I x L j f
    refine (hC g).trans (mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le
      (Finset.sum_nonneg fun j _ => hn j) fun j hj => ?_) C.2)
    exact (seminorm_toChartTest_le I x K hTarget f hf j).trans
      (Finset.single_le_sum (fun i _ => hn i) (Finset.mem_range_succ_iff.mpr
        (Finset.le_sup (f := id) hj)))
  let := testTopology V Y
  refine ⟨?_, D, fun _ => rfl, hD⟩
  change Continuous D
  rw [continuous_iff_le_induced]
  apply sInf_le
  refine ⟨?_, isTopologicalAddGroup_induced (D.restrictScalars ℝ),
    continuousSMul_induced (D.restrictScalars ℝ), LocallyConvexSpace.induced (D.restrictScalars ℝ)⟩
  intro x
  rw [continuous_induced_rng]
  exact (hD.chartCLM I x).continuous

private theorem smooth_one_on_compact {K : Set Y} (hK : IsCompact K) :
    ∃ b : ManifoldTestFunction 𝓘(ℝ, V) Y, ∀ y ∈ K, b.val y = 1 := by
  let := ChartedSpace.locallyCompactSpace V Y
  obtain ⟨T, hT, hKT, _⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  obtain ⟨f, h1, h0, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, V) (n := ⊤) hK.isClosed hKT
  have ht : HasCompactSupport (fun y => (f y : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact hT
    intro y hy
    by_contra h
    exact hy (by simp [h0 y h])
  refine ⟨⟨_, Complex.ofRealCLM.contDiff.contMDiff.comp f.contMDiff, ht⟩, fun y hy => ?_⟩
  change (f y : ℂ) = 1
  have he : ∀ᶠ z in 𝓝 y, f z = 1 := h1.filter_mono (nhds_le_nhdsSet hy)
  simp [he.self_of_nhds]

omit [FiniteDimensional ℝ V] [SecondCountableTopology Y] [IsManifold I ∞ Y] [T2Space Y] in
private theorem localEstimate_sum {Q Λ : Type} [TopologicalSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] [Fintype Λ] (μ : Measure Q) (F : Q → Y) (hF : Continuous F)
    (c : Λ → ℂ) (d : Λ → Q → ℂ) (hd : ∀ i, Integrable (d i) μ)
    {K : Set Y} {P : Tests → ℂ}
    (he : ∀ f : Tests, tsupport f.val ⊆ K →
      P f = ∑ i, c i * ∫ q, d i q * f.val (F q) ∂μ) : HasLocalEstimate K P := by
  have hi (i : Λ) (f : Tests) : Integrable (fun q => d i q * f.val (F q)) μ := by
    have hc := f.property.1.continuous
    obtain ⟨B, hB⟩ := f.property.2.isCompact.exists_bound_of_continuousOn hc.continuousOn
    apply (hd i).mul_bdd (c := max B 0) (hc.comp hF).aestronglyMeasurable
    refine Eventually.of_forall fun q => ?_
    by_cases h : F q ∈ tsupport f.val
    · exact (hB _ h).trans (le_max_left _ _)
    · rw [Function.comp_apply, image_eq_zero_of_notMem_tsupport h, norm_zero]
      exact le_max_right _ _
  let A (i : Λ) : Tests →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ q, d i q * f.val (F q) ∂μ
    map_add' := by
      intro f g
      simp only [Submodule.coe_add, Pi.add_apply, mul_add, integral_add (hi i f) (hi i g)]
    map_smul' := by
      intro t f
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, mul_smul_comm,
        integral_smul, RingHom.id_apply] }
  let C (i : Λ) := ∫ q, ‖d i q‖ ∂μ
  refine ⟨∑ i, c i • A i, ∑ i, ‖c i‖ * C i, Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _), ?_, ?_⟩
  · intro f hf
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact (he f hf).symm
  · intro f B _ hB
    rw [LinearMap.sum_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [LinearMap.smul_apply, norm_smul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖∫ q, d i q * f.val (F q) ∂μ‖ ≤ (∫ q, ‖d i q‖ ∂μ) * B
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le ((hd i).norm.mul_const B)
    refine Eventually.of_forall fun q => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

end CompactTests

open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily
open Langlands.QuotientIntegration SimultaneousTransfer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

section Orbit

variable {G Y : Type} [Group G] (B : TwistedSpace G Y) (p : Y) {H : Subgroup G}
  (i : H ≤ B.centralizer p)

private def orbitPoint : LeftQuotient H → Y :=
  descend H (fun x => B.conj x p) (fun z x => by
    have h : B.conj z.val p = p := i z.property
    rw [B.conj_mul, h])

private theorem orbit_cutoff [TopologicalSpace Y] (w : G →* ℂˣ)
    (b f : Y → ℂ) {K : Set Y} (hb : ∀ y ∈ K, b y = 1) (hf : tsupport f ⊆ K)
    (q : LeftQuotient H) :
    weightedOrbit B p i w f q = weightedOrbit B p i w b q * f (orbitPoint B p i q) := by
  unfold weightedOrbit
  split
  · induction q using Quotient.inductionOn with
    | h x =>
      change (w x : ℂ) * f (B.conj x p) = (w x : ℂ) * b (B.conj x p) * f (B.conj x p)
      by_cases h : B.conj x p ∈ tsupport f
      · rw [hb _ (hf h), mul_one]
      · rw [image_eq_zero_of_notMem_tsupport h, mul_zero, mul_zero]
  · simp

end Orbit

set_option maxHeartbeats 1200000 in
/-- Pointwise perturbation limits are distributions whenever the individual
densities are eventually integrable on each test. -/
theorem perturbationContinuity
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [IsManifold 𝓘(ℝ, V) ∞ (rationalPoints G)]
    [IsAffineHom G.X.hom] [MeasurableSpace E] [BorelSpace E]
    (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) :
    PerturbationContinuityStatement V X w := by
  classical
  let := rationalPoint_t2Space ℝ G
  let := testTopology V (rationalPoints G)
  intro p dg dh _ _ r J h
  have : (regularApproach R a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (dense_inner_ne_zero ((restrictedRoots a R).erase 0) (Finset.notMem_erase _ _) 0)
  have : (regularApproach R a).IsCountablyGenerated := by
    unfold regularApproach
    infer_instance
  refine distribution_limit (l := regularApproach R a)
    (P := fun u f => X.perturbationSum w p dg dh f r u) (fun f => (h f).2) ?_
  intro K hK
  obtain ⟨b, hb⟩ := smooth_one_on_compact (V := V) hK
  filter_upwards [(h b).1] with u hu
  let y := D.point (X.exp u * p)
  let F := orbitPoint (rationalTwist θ) y (X.perturbation_le p u)
  have hF : Continuous F := by
    apply (leftQuotient_isOpenQuotientMap (D.stabilizer (X.C p))).isQuotientMap.continuous_iff.mpr
    change Continuous (fun x : rationalPoints G => x⁻¹ * y * rationalPoints.map θ.hom x)
    exact (continuous_id.inv.mul continuous_const).mul
      (continuous_rationalPointMap ℝ θ.hom.hom.hom)
  refine localEstimate_sum ((X.measures p).orbit dg dh).ν F hF
    (fun L : leviSpaces R a => Weighted.leviCorrection R a L.val (r u) *
      (realDiscriminantRoot θ y : ℂ)) _ hu ?_
  intro f hf
  unfold RealJData.perturbationSum RealJData.perturbedJ
  apply Finset.sum_congr rfl
  intro L _
  rw [← mul_assoc]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  unfold RealJData.density
  rw [orbit_cutoff _ _ _ w b.val f.val hb hf, mul_right_comm]

end Langlands.Stabilization.Local.WeightedReal
