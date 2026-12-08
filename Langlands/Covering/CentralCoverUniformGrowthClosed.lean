import Langlands.Covering.CentralCoverUniformGrowthFrechetInstances
import Langlands.Covering.CentralCoverEnvelopingAction
import Langlands.Geometry.Manifold.SmoothGroupUniformLimit
import Langlands.Global.AdelicRepresentationHeightPropernessProof
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.MetricSpace.Algebra

/-! # Closedness of the derivative realization of the uniform-growth spaces on a covering -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry NumberField Filter Set Topology
open scoped CategoryTheory.MonObj ENNReal Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.Geometry.Manifold
open Langlands.Automorphic.GroupSchemeFunctions
  (AdelicEnvelopingAlgebra AdelicDifferentialCommutator InfinitePlotSmoothFunctions)

section Weight

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {N : ℕ} (rho : Langlands.GroupScheme.MatrixRepresentation G (Fin N)) (hN : 0 < N) (R : ℝ)

include hN in
private theorem continuous_growthWeight :
    Continuous fun x : AdelicGroupPoints F G =>
      ((RepresentationGrowth.adelicSourceNorm F G rho x ^ R : ℝ) : ℂ) := by
  let c : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
  have hc : 0 < c := pow_pos (by exact_mod_cast hN) _
  have hν : RepresentationGrowth.adelicSourceNorm F G rho =
      fun x => c⁻¹ * RepresentationGrowth.adelicHeight F G rho x := by
    funext x
    rw [RepresentationGrowth.adelicHeight_eq_scalar_mul_sourceNorm F G rho x,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hcont : Continuous (RepresentationGrowth.adelicSourceNorm F G rho) :=
    hν.symm ▸ continuous_const.mul (RepresentationGrowth.continuous_adelicHeight F G rho hN)
  exact Complex.continuous_ofReal.comp (hcont.rpow_const fun x =>
    Or.inl (RepresentationGrowth.adelicSourceNorm_pos F G rho hN x).ne')

end Weight

section Manifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A function smooth on an open neighbourhood of a point agrees near that point with a
function smooth on the whole manifold (multiply by a smooth bump function). -/
private theorem exists_contMDiff_eventuallyEq [T2Space M] [IsManifold I ∞ M]
    {U : Set M} (hU : IsOpen U) {c : M} (hc : c ∈ U) {f : M → ℂ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f U) :
    ∃ g : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ g ∧ g =ᶠ[𝓝 c] f := by
  obtain ⟨χ, -, hχU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) c).mem_iff.mp (hU.mem_nhds hc)
  refine ⟨fun x => χ x • f x, contMDiff_of_tsupport fun x hx => ?_, ?_⟩
  · have hxU : x ∈ U := hχU (tsupport_smul_subset_left _ _ hx)
    exact χ.contMDiffAt.smul ((hf x hxU).contMDiffAt (hU.mem_nhds hxU))
  · filter_upwards [χ.eventuallyEq_one] with x hx
    simp only [hx, Pi.one_apply, one_smul]

variable [Group M] [LieGroup I ∞ M]

omit [FiniteDimensional ℝ E'] [LieGroup I ∞ M] in
/-- The derivative of a function in an invariant direction at a point depends only on the
germ of the function at that point. -/
private theorem groupDirectionalValue_congr [ContinuousMul M] (X : GroupLieAlgebra I M)
    {f f' : M → ℂ} {x : M} (hff' : f =ᶠ[𝓝 x] f') :
    groupDirectionalValue I X f x = groupDirectionalValue I X f' x := by
  have ht : Tendsto (fun y : M => x * y) (𝓝 1) (𝓝 x) :=
    (continuous_const.mul continuous_id).tendsto' 1 x (mul_one x)
  have hL : (fun y => f (x * y)) =ᶠ[𝓝 1] (fun y => f' (x * y)) := ht.eventually hff'
  simp only [groupDirectionalValue, mvfderiv, hL.mfderiv_eq]
  rfl

end Manifold

section Lift

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G}

omit [IsTopologicalGroup E] in
/-- A covering map has a continuous section over a neighbourhood of the identity of `G(F∞)`,
which sends the identity to the identity and inverts `π` near the identity of `E`. -/
private theorem exists_infiniteLift (hπ : IsCoveringMap π) :
    ∃ (U : Set (InfiniteAdelicGroupPoints F G)) (lift : InfiniteAdelicGroupPoints F G → E),
      IsOpen U ∧ (1 : InfiniteAdelicGroupPoints F G) ∈ U ∧ ContinuousOn lift U ∧ lift 1 = 1 ∧
      (∀ x ∈ U, π (lift x) = AdelicGroupPoints.ofInfinite F G x) ∧
      ∀ᶠ y in 𝓝 (1 : E), ∀ x, π y = AdelicGroupPoints.ofInfinite F G x → lift x = y := by
  obtain ⟨o, ho, hp'⟩ := hπ.isLocalHomeomorph (1 : E)
  have hpo (y : E) : π y = o y := congrFun hp' y
  have hone : AdelicGroupPoints.ofInfinite F G 1 ∈ o.target := by
    rw [map_one, ← map_one π, hpo]
    exact o.map_source ho
  refine ⟨AdelicGroupPoints.ofInfinite F G ⁻¹' o.target,
    fun x => o.symm (AdelicGroupPoints.ofInfinite F G x),
    o.open_target.preimage (AdelicGroupPoints.ofInfinite F G).continuous, hone,
    o.continuousOn_symm.comp (AdelicGroupPoints.ofInfinite F G).continuous.continuousOn
      (fun _ hx => hx), ?_, fun x hx => (hpo _).trans (o.right_inv hx), ?_⟩
  · change o.symm (AdelicGroupPoints.ofInfinite F G 1) = 1
    rw [map_one, ← map_one π, hpo]
    exact o.left_inv ho
  · filter_upwards [o.open_source.mem_nhds ho] with y hy x hx
    rw [← hx, hpo]
    exact o.left_inv hy

/-- Along a local section of `π` over `G(F∞)`, a function on the covering is given near a
point by a left translate of an archimedean slice. -/
private theorem lift_slice_germ {U : Set (InfiniteAdelicGroupPoints F G)} (hU : IsOpen U)
    {lift : InfiniteAdelicGroupPoints F G → E} (hLift : ContinuousOn lift U)
    (hπLift : ∀ x ∈ U, π (lift x) = AdelicGroupPoints.ofInfinite F G x)
    {ψ : E → ℂ} (e : E) {x : InfiniteAdelicGroupPoints F G} (hx : x ∈ U)
    {h : InfiniteAdelicGroupPoints F G → ℂ} (hh : IsArchimedeanSlice π ψ (e * lift x) h) :
    (fun y => ψ (e * lift y)) =ᶠ[𝓝 x] fun y => h (x⁻¹ * y) := by
  have hdiv : Tendsto (fun y => (lift x)⁻¹ * lift y) (𝓝 x) (𝓝 1) := by
    have hconst : Tendsto (fun _ : InfiniteAdelicGroupPoints F G => (lift x)⁻¹) (𝓝 x)
        (𝓝 (lift x)⁻¹) := tendsto_const_nhds
    simpa only [inv_mul_cancel] using
      hconst.mul ((hLift x hx).continuousAt (hU.mem_nhds hx)).tendsto
  filter_upwards [hdiv hh, hU.mem_nhds hx] with y hy hyU
  have hproj : π ((lift x)⁻¹ * lift y) = AdelicGroupPoints.ofInfinite F G (x⁻¹ * y) := by
    simp only [map_mul, map_inv, hπLift x hx, hπLift y hyU]
  simpa only [mul_assoc, mul_inv_cancel_left] using hy (x⁻¹ * y) hproj

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

/-- Along a local section of `π`, a smooth function on the covering pulls back to a smooth
function on the domain of the section. -/
private theorem lift_contMDiffOn {U : Set (InfiniteAdelicGroupPoints F G)} (hU : IsOpen U)
    {lift : InfiniteAdelicGroupPoints F G → E} (hLift : ContinuousOn lift U)
    (hπLift : ∀ x ∈ U, π (lift x) = AdelicGroupPoints.ofInfinite F G x)
    {ψ : E → ℂ} (hψ : IsSmoothFunction π ψ) (e : E) :
    letI := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    letI := smoothChartedSpace F G hsmooth
    ContMDiffOn 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞ (fun x => ψ (e * lift x)) U := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  intro x hx
  obtain ⟨h, hh⟩ := hψ.2.1 (e * lift x)
  have hEq := lift_slice_germ hU hLift hπLift e hx hh
  have hhs : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞ h.val :=
    (isPlotSmooth_iff_contMDiff F G hsmooth h.val).mp h.property
  have hleft : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, smoothModel F d) ∞
      (fun y : InfiniteAdelicGroupPoints F G => x⁻¹ * y) :=
    contMDiff_const.mul contMDiff_id
  exact ((hhs.comp hleft).contMDiffAt.congr_of_eventuallyEq hEq).contMDiffWithinAt

variable {hsmooth} (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- Along a local section of `π`, the derivative of the pull-back of a smooth function in an
invariant direction is the pull-back of the derivative along the corresponding generator of
the enveloping algebra. -/
private theorem lift_groupDirectionalValue (hπ : IsFiniteCentralCovering π)
    {U : Set (InfiniteAdelicGroupPoints F G)} (hU : IsOpen U)
    {lift : InfiniteAdelicGroupPoints F G → E} (hLift : ContinuousOn lift U)
    (hπLift : ∀ x ∈ U, π (lift x) = AdelicGroupPoints.ofInfinite F G x)
    {ψ : E → ℂ} (hψ : IsSmoothFunction π ψ) (e : E) :
    letI := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    ∀ (X : GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)) (x : _),
      x ∈ U → groupDirectionalValue 𝓘(ℝ, smoothModel F d) X (fun y => ψ (e * lift y)) x =
        coverEnvelopingValue hcalc hψ (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X))
          (e * lift x) := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  intro X x hx
  obtain ⟨h, hh⟩ := hψ.2.1 (e * lift x)
  have hEq := lift_slice_germ hU hLift hπLift e hx hh
  have hc : Continuous (fun y : InfiniteAdelicGroupPoints F G => x * y) :=
    continuous_const.mul continuous_id
  have hmul : Tendsto (fun y : InfiniteAdelicGroupPoints F G => x * y) (𝓝 1) (𝓝 x) := by
    simpa only [mul_one] using hc.tendsto 1
  have hEq' : (fun y : InfiniteAdelicGroupPoints F G => ψ (e * lift (x * y))) =ᶠ[𝓝 1]
      fun y => h.val (1 * y) := by
    simpa only [Function.comp_def, inv_mul_cancel_left, one_mul] using hEq.comp_tendsto hmul
  rw [coverEnvelopingValue_of_slice hcalc hπ hψ _ hh, plotSmoothEnvelopingAction_real_generator]
  change mvfderiv 𝓘(ℝ, smoothModel F d) (fun y => ψ (e * lift (x * y))) 1 X =
    mvfderiv 𝓘(ℝ, smoothModel F d) (fun y => h.val (1 * y)) 1 X
  unfold mvfderiv
  rw [hEq'.mfderiv_eq]
  rfl

/-- If a family `k` of functions on an open set `U ⊆ G(F∞)`, indexed additively and
homogeneously by the enveloping algebra, differentiates along each real generator as left
multiplication by that generator on `U`, then every plot-smooth function agreeing with `k c`
near a point of `U` has its derivative along `a` agreeing with `k (a * c)` near that point. -/
private theorem plotSmoothEnvelopingAction_eventuallyEq_family
    {U : Set (InfiniteAdelicGroupPoints F G)} (hU : IsOpen U)
    (k : AdelicEnvelopingAlgebra F G hsmooth → InfiniteAdelicGroupPoints F G → ℂ)
    (hadd : ∀ a c, k (a + c) = k a + k c) (hsmul : ∀ (z : ℂ) a, k (z • a) = z • k a)
    (hder : letI := fun w : NumberField.InfinitePlace F =>
        InfinitePlaceGroupPoints.completionRCLike F w
      letI := smoothChartedSpace F G hsmooth
      letI := smoothLieGroup F G hsmooth
      letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
        (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
      ∀ (X : GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)) a,
        EqOn (groupDirectionalValue 𝓘(ℝ, smoothModel F d) X (k a))
          (k (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) * a)) U)
    (a c : AdelicEnvelopingAlgebra F G hsmooth) {h : InfinitePlotSmoothFunctions F G}
    {x : InfiniteAdelicGroupPoints F G} (hx : x ∈ U) (hh : h.val =ᶠ[𝓝 x] k c) :
    (plotSmoothEnvelopingAction F G hsmooth hcalc a h).val =ᶠ[𝓝 x] k (a * c) := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  revert c h x
  obtain ⟨y, rfl⟩ := RingCon.mkₐ_surjective (α := ℂ)
    (UniversalEnvelopingAlgebra.ringCon ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G))) a
  induction y using TensorAlgebra.induction with
  | algebraMap z =>
    intro c h x hx hh
    rw [AlgHom.commutes]
    change (plotSmoothEnvelopingAction F G hsmooth hcalc
        (algebraMap ℂ (AdelicEnvelopingAlgebra F G hsmooth) z) h).val =ᶠ[𝓝 x]
      k (algebraMap ℂ (AdelicEnvelopingAlgebra F G hsmooth) z * c)
    rw [AlgHom.commutes, Module.algebraMap_end_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hsmul]
    exact hh.fun_comp (z • ·)
  | «ι» Z =>
    intro c h x hx hh
    change (plotSmoothEnvelopingAction F G hsmooth hcalc (UniversalEnvelopingAlgebra.ι ℂ Z)
        h).val =ᶠ[𝓝 x] k (UniversalEnvelopingAlgebra.ι ℂ Z * c)
    rw [plotSmoothEnvelopingAction_generator]
    induction Z using TensorProduct.inductionOn with
    | tmul z X =>
      have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [complexPlotSmoothLieAction_tmul, hz, map_smul, smul_mul_assoc, hsmul]
      refine EventuallyEq.fun_comp (f := (plotSmoothDifferential F G hsmooth X h).val) ?_ (z • ·)
      filter_upwards [hh.eventuallyEq_nhds, hU.mem_nhds hx] with y hy hyU
      exact (groupDirectionalValue_congr X hy).trans (hder X c hyU)
    | add Z W hZ hW =>
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, add_mul, hadd]
      exact hZ.add hW
  | mul y₁ y₂ h₁ h₂ =>
    intro c h x hx hh
    simp only [map_mul, Module.End.mul_apply, mul_assoc]
    exact h₁ _ hx (h₂ c hx hh)
  | add y₁ y₂ h₁ h₂ =>
    intro c h x hx hh
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, add_mul, hadd]
    exact (h₁ c hx hh).add (h₂ c hx hh)

end Lift

section Uniform

/-- Locally uniform convergence of bounded functions multiplied by a fixed continuous weight. -/
private theorem tendstoLocallyUniformly_mul_weight {X : Type*} [TopologicalSpace X]
    {w : X → ℂ} (hw : Continuous w) {Idx : Type*} {l : Filter Idx}
    {b : Idx → lp (fun _ : X => ℂ) ∞} {c : lp (fun _ : X => ℂ) ∞} (h : Tendsto b l (𝓝 c)) :
    TendstoLocallyUniformly (fun i x => b i x * w x) (fun x => c x * w x) l := by
  have hu : TendstoUniformly (fun i x => b i x) (fun x => c x) l := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [h (Metric.ball_mem_nhds c hε)] with i hi x
    change b i ∈ Metric.ball c ε at hi
    rw [Metric.mem_ball, dist_eq_norm] at hi
    rw [dist_comm, dist_eq_norm]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (b i - c) x).trans_lt hi
  have hwlim : TendstoLocallyUniformly (fun _ : Idx => w) w l := by
    apply TendstoUniformly.tendstoLocallyUniformly
    exact Metric.tendstoUniformly_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ => by simpa only [dist_self] using hε
  exact hu.tendstoLocallyUniformly.fun_mul₀_of_isBoundedUnder hwlim
    (fun _ => isBoundedUnder_of ⟨‖c‖, fun x => by
      rw [dist_zero_right]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero c x⟩)
    (fun x => ((hw.tendsto x).dist tendsto_const_nhds).isBoundedUnder_le)

end Uniform

section Closed

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {N : ℕ} (rho : Langlands.GroupScheme.MatrixRepresentation G (Fin N))
  (π : E →* AdelicGroupPoints F G) (σ : AdelicGroupPoints.rationalSubgroup F G →* E)
  (hN : 0 < N) (hrho : GroupScheme.IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

local notation "UEA" => AdelicEnvelopingAlgebra F G hsmooth

local notation "𝔉" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L

local notation "B" => lp (fun _ : E => ℂ) ∞

/-- For a covering map, the weighted derivatives of an element of `UniformGrowthFrechetSpace`
along all elements of the enveloping algebra, as one continuous linear map into the product
of the Banach spaces of bounded functions on the covering. -/
def UniformGrowthFrechetSpace.derivativeCoordinates (hπ : IsCoveringMap π) :
    𝔉 →L[ℂ] (UEA → B) :=
  ContinuousLinearMap.pi (weightedDerivativeCLM hsmooth hcalc rho π σ hN hrho R L hπ)

omit [IsTopologicalGroup E] in
/-- The derivative coordinates induce the topology of `UniformGrowthFrechetSpace`. -/
theorem UniformGrowthFrechetSpace.isInducing_derivativeCoordinates (hπ : IsCoveringMap π) :
    IsInducing (UniformGrowthFrechetSpace.derivativeCoordinates hsmooth hcalc rho π σ hN hrho R L
      hπ) := by
  constructor
  change (⨅ a : UEA, TopologicalSpace.induced
      (weightedDerivative hsmooth hcalc rho π σ hN hrho R L a) inferInstance) =
    TopologicalSpace.induced (UniformGrowthFrechetSpace.derivativeCoordinates hsmooth hcalc rho π
      σ hN hrho R L hπ) (⨅ a : UEA, TopologicalSpace.induced (fun p : UEA → B => p a)
        inferInstance)
  simp only [induced_iInf, induced_compose]
  rfl

omit [IsTopologicalGroup E] in
/-- For a finite-level subgroup `L`, the function of an element of `UniformGrowthFrechetSpace`
is a smooth function on the covering. -/
theorem UniformGrowthFrechetSpace.isSmoothFunction (hL : IsFiniteLevelSubgroup π L) (f : 𝔉) :
    IsSmoothFunction π (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f) :=
  ⟨(f : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.2.1,
    fun e => ⟨_, sliceFamily_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L f e⟩,
    L, hL, (f : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.2.2.1⟩

/-- A limit of derivative coordinates of a filter of elements is the family of derivative
coordinates of an element: the limit functions are smooth along a local section of the
covering by the local smooth-limit theorem, and their derivatives are the limits of the
derivatives. -/
private theorem exists_of_tendsto_coordinates (hπ : IsFiniteCentralCovering π)
    (hL : IsFiniteLevelSubgroup π L) {Idx : Type*} {l : Filter Idx} [l.NeBot]
    (f : Idx → 𝔉) (b : UEA → B)
    (hb : ∀ a, Tendsto (fun i => UniformGrowthFrechetSpace.derivativeCoordinates hsmooth hcalc
      rho π σ hN hrho R L hπ.isCoveringMap (f i) a) l (𝓝 (b a))) :
    ∃ f₀ : 𝔉, UniformGrowthFrechetSpace.derivativeCoordinates hsmooth hcalc rho π σ hN hrho R L
      hπ.isCoveringMap f₀ = b := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let w (e : E) : ℂ := ((RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R : ℝ) : ℂ)
  have hwpos (e : E) : 0 < RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R :=
    Real.rpow_pos_of_pos (RepresentationGrowth.adelicSourceNorm_pos F G rho hN (π e)) R
  have hw0 (e : E) : w e ≠ 0 := Complex.ofReal_ne_zero.mpr (hwpos e).ne'
  have hwc : Continuous w :=
    (continuous_growthWeight rho hN R).comp hπ.isCoveringMap.continuous
  let φ (i : Idx) : E → ℂ := UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f i)
  have hsm (i : Idx) : IsSmoothFunction π (φ i) :=
    UniformGrowthFrechetSpace.isSmoothFunction hsmooth hcalc rho π σ hN hrho R L hL (f i)
  let Φ (i : Idx) (a : UEA) : E → ℂ := coverEnvelopingValue hcalc (hsm i) a
  have hΦ (i : Idx) (a : UEA) (e : E) :
      Φ i a e = weightedDerivative hsmooth hcalc rho π σ hN hrho R L a (f i) e * w e := by
    have hs := sliceFamily_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L (f i) e
    rw [weightedDerivative_apply_of_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L
      hπ.isCoveringMap a (f i) e hs, mul_assoc, inv_mul_cancel₀ (hw0 e), mul_one]
    exact coverEnvelopingValue_of_slice hcalc hπ (hsm i) a hs
  have hΦone (i : Idx) (e : E) : Φ i 1 e = φ i e := by
    rw [hΦ, mul_comm]
    exact (toFun_apply_eq_weight_mul hsmooth hcalc rho π σ hN hrho R L (f i) e).symm
  let g (a : UEA) (e : E) : ℂ := b a e * w e
  have hlim (a : UEA) : TendstoLocallyUniformly (fun i => Φ i a) (g a) l := by
    have h := tendstoLocallyUniformly_mul_weight hwc (hb a)
    convert h using 1
    funext i e
    exact hΦ i a e
  have hpt (a : UEA) (e : E) : Tendsto (fun i => Φ i a e) l (𝓝 (g a e)) :=
    (tendstoLocallyUniformlyOn_univ.mpr (hlim a)).tendsto_at (mem_univ e)
  have hcont (a : UEA) : Continuous (g a) :=
    (hlim a).continuous (Frequently.of_forall fun i =>
      (coverEnvelopingValue_smooth hcalc hπ (hsm i) a).1)
  have hgadd (a c : UEA) : g (a + c) = g a + g c := funext fun e =>
    tendsto_nhds_unique (hpt (a + c) e) (((hpt a e).add (hpt c e)).congr fun i => by
      simp only [Φ, coverEnvelopingValue, map_add, LinearMap.add_apply, Submodule.coe_add,
        Pi.add_apply])
  have hgsmul (z : ℂ) (a : UEA) : g (z • a) = z • g a := funext fun e =>
    tendsto_nhds_unique (hpt (z • a) e) ((tendsto_const_nhds.mul (hpt a e)).congr fun i => by
      simp only [Φ, coverEnvelopingValue, map_smul, LinearMap.smul_apply, Submodule.coe_smul,
        Pi.smul_apply, smul_eq_mul])
  have hleft : IsLeftInvariantUnder σ.range (g 1) := fun x hx e =>
    tendsto_nhds_unique (hpt 1 (x * e)) ((hpt 1 e).congr fun i => by
      rw [hΦone, hΦone]
      exact ((f i : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.1 x hx e).symm)
  have hright : IsRightInvariantUnder L (g 1) := fun x hx e =>
    tendsto_nhds_unique (hpt 1 (e * x)) ((hpt 1 e).congr fun i => by
      rw [hΦone, hΦone]
      exact ((f i : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.2.2.1
        x hx e).symm)
  obtain ⟨U, lift, hUo, hU1, hLift, hlift1, hπLift, hloc⟩ := exists_infiniteLift hπ.isCoveringMap
  let M := 𝓘(ℝ, smoothModel F d)
  let gen (X : GroupLieAlgebra M (InfiniteAdelicGroupPoints F G)) : UEA :=
    UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)
  have hτ : Tendsto (fun y : E => AdelicGroupPoints.infinite F G (π y)) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun y : E => AdelicGroupPoints.infinite F G (π y)) :=
      (AdelicGroupPoints.infinite F G).continuous.comp hπ.isCoveringMap.continuous
    simpa only [map_one] using hc.tendsto 1
  have hslice (e : E) : ∃ h : InfinitePlotSmoothFunctions F G,
      IsArchimedeanSlice π (g 1) e h.val ∧
        ∀ a, (plotSmoothEnvelopingAction F G hsmooth hcalc a h).val 1 = g a e := by
    let k (a : UEA) (x : InfiniteAdelicGroupPoints F G) : ℂ := g a (e * lift x)
    have hk := contMDiffOn_of_tendstoLocallyUniformlyOn_invariantDerivatives
      (E := smoothModel F d) (G := InfiniteAdelicGroupPoints F G) (l := l) hUo
      (fun X a => gen X * a) (f := fun i a x => Φ i a (e * lift x)) (g := k)
      (fun i a => lift_contMDiffOn hsmooth hUo hLift hπLift
        (coverEnvelopingValue_smooth hcalc hπ (hsm i) a) e)
      (fun i a X x hx => (lift_groupDirectionalValue hcalc hπ hUo hLift hπLift
        (coverEnvelopingValue_smooth hcalc hπ (hsm i) a) e X x hx).trans
          (congrFun (coverEnvelopingValue_mul hcalc hπ (hsm i) (gen X) a) _).symm)
      (fun a => (tendstoLocallyUniformlyOn_univ.mpr (hlim a)).comp (fun x => e * lift x)
        (mapsTo_univ _ _) (continuousOn_const.mul hLift))
    obtain ⟨h₀, hh₀, hEq₀⟩ := exists_contMDiff_eventuallyEq hUo hU1 (hk.1 1)
    let h : InfinitePlotSmoothFunctions F G :=
      ⟨h₀, (isPlotSmooth_iff_contMDiff F G hsmooth h₀).mpr hh₀⟩
    refine ⟨h, ?_, fun a => ?_⟩
    · filter_upwards [hloc, hτ.eventually hEq₀] with y hy hy' x hx
      have hxy : x = AdelicGroupPoints.infinite F G (π y) := by
        rw [hx, AdelicGroupPoints.infinite_ofInfinite]
      change g 1 (e * y) = h₀ x
      rw [← hy x hx, hxy, hy']
    · have hfam := plotSmoothEnvelopingAction_eventuallyEq_family hcalc hUo k
        (fun a c => funext fun x => congrFun (hgadd a c) (e * lift x))
        (fun z a => funext fun x => congrFun (hgsmul z a) (e * lift x))
        (fun X a => hk.2 a X) a 1 (h := h) hU1 hEq₀
      rw [hfam.eq_of_nhds, mul_one]
      change g a (e * lift 1) = g a e
      rw [hlift1, mul_one]
  choose h₀ hh₀ hh₀a using hslice
  let f₀ : 𝔉 := ⟨g 1, hleft, hcont 1, hright, h₀, hh₀, fun a => ⟨‖b a‖, fun e => by
    rw [hh₀a]
    change ‖b a e * w e‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hwpos e)]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero (b a) e)
      (hwpos e).le⟩⟩
  refine ⟨f₀, funext fun a => Subtype.ext (funext fun e => ?_)⟩
  change weightedDerivative hsmooth hcalc rho π σ hN hrho R L a f₀ e = b a e
  rw [weightedDerivative_apply_of_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L
    hπ.isCoveringMap a f₀ e (hh₀ e), hh₀a]
  change b a e * w e * (w e)⁻¹ = b a e
  rw [mul_assoc, mul_inv_cancel₀ (hw0 e), mul_one]

/-- For a finite central covering and a finite-level subgroup `L`, the derivative
coordinates realize `UniformGrowthFrechetSpace` as a closed subspace of the product of the
Banach spaces of bounded functions on the covering. -/
theorem UniformGrowthFrechetSpace.isClosed_range_derivativeCoordinates
    (hπ : IsFiniteCentralCovering π) (hL : IsFiniteLevelSubgroup π L) :
    IsClosed (range (UniformGrowthFrechetSpace.derivativeCoordinates hsmooth hcalc rho π σ hN
      hrho R L hπ.isCoveringMap)) := by
  let T := UniformGrowthFrechetSpace.derivativeCoordinates hsmooth hcalc rho π σ hN hrho R L
    hπ.isCoveringMap
  apply isClosed_of_closure_subset
  intro b hb
  let l : Filter (range T) := comap Subtype.val (𝓝 b)
  let : l.NeBot := mem_closure_iff_comap_neBot.mp hb
  let f (x : range T) := Classical.choose x.property
  have hf (x : range T) : T (f x) = x.val := Classical.choose_spec x.property
  refine exists_of_tendsto_coordinates hsmooth hcalc rho π σ hN hrho R L hπ hL
    (l := l) f b (fun a => ?_)
  have ht : Tendsto (Subtype.val : range T → UEA → B) l (𝓝 b) := tendsto_comap
  simpa only [Function.comp_def, ← hf] using ((continuous_apply a).tendsto b).comp ht

end Closed

end Langlands.Covering.CentralCover
