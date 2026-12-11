import Langlands.Algebra.NestedAdjointTransverseDeterminant
import Langlands.Representation.Archimedean.RealAdjointCartanWeight
import Langlands.Representation.Archimedean.RealAdjointCentralizerSliceWeightInvariance

/-! # Harmonicity of the transverse weight at a common Cartan -/

open Filter Function LieAlgebra LieModule Module TensorProduct
open scoped ContDiff TensorProduct Topology

noncomputable section

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.LinearAlgebra

private theorem bilinFormLaplacian_compCLM_at {V E F κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype κ] [DecidableEq κ]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (b : Basis κ ℝ V)
    {f : V → E} {x : V} (hf : ContDiffAt ℝ 2 f x) (A : E →L[ℝ] F) :
    bilinFormLaplacian B hB b (A ∘ f) x = A (bilinFormLaplacian B hB b f x) := by
  simp only [bilinFormLaplacian, A.iteratedFDeriv_comp_left hf le_rfl, map_sum]
  rfl

private theorem bilinFormLaplacian_congr_at {V E κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] [DecidableEq κ]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (b : Basis κ ℝ V)
    {f g : V → E} {x : V} (h : f =ᶠ[𝓝 x] g) :
    bilinFormLaplacian B hB b f x = bilinFormLaplacian B hB b g x := by
  rw [bilinFormLaplacian, bilinFormLaplacian, (h.iteratedFDeriv ℝ 2).self_of_nhds]

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {s : L}

local notation "LC" => ℂ ⊗[ℝ] L
local notation "oneTensor" y => TensorProduct.tmul ℝ (1 : ℂ) y
local notation "Z" => adjointCentralizer (K := ℝ) s
local notation "P" => LinearMap.range (ad ℝ L s)

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

private theorem fderiv_adjointTransverseWeight_lie (u : Z) {x : Z}
    (hx : adjointTransverseDeterminant s x ≠ 0) :
    fderiv ℝ (adjointTransverseWeight s) x ⁅u, x⁆ = 0 := by
  let z₀ : Z := ⟨s, lie_self s⟩
  let z := x - z₀
  have hxz : z₀ + z = x := add_sub_cancel z₀ x
  have hlie : ⁅u, z₀⁆ = 0 := by
    apply Subtype.ext
    change ⁅(u : L), s⁆ = 0
    rw [← lie_skew, show ⁅s, (u : L)⁆ = 0 from u.2, neg_zero]
  have hz : IsUnit (adjointCentralizerTransverseAction s (z₀ + z)) := by
    rw [hxz, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hx
  have h := fderiv_realAdjointCentralizerSliceWeight_lie_eq_zero (s := s) u (z := z) hz
  change fderiv ℝ (fun y : Z ↦ adjointTransverseWeight s (z₀ + y)) z ⁅u, z⁆ = 0 at h
  rw [fderiv_comp_add_left, hxz, show ⁅u, z⁆ = ⁅u, x⁆ by simp [z, lie_sub, hlie]] at h
  exact h

variable (t : adjointCentralizer (K := ℝ) s)

local notation "W" => adjointCentralizer (K := ℝ) t
local notation "Y" => adjointCentralizer (K := ℝ) (t : L)

private local instance (priority := 1100) : NormedAddCommGroup W := realLieAlgebraNorm W
private local instance (priority := 1100) : NormedSpace ℝ W := realLieAlgebraNormedSpace W
private local instance : MetricSpace W := (realLieAlgebraNorm W).toMetricSpace
private local instance : UniformSpace W := (realLieAlgebraNorm W).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace W :=
  (realLieAlgebraNorm W).toMetricSpace.toUniformSpace.toTopologicalSpace

private local instance (priority := 1100) : NormedAddCommGroup Y := realLieAlgebraNorm Y
private local instance (priority := 1100) : NormedSpace ℝ Y := realLieAlgebraNormedSpace Y
private local instance : MetricSpace Y := (realLieAlgebraNorm Y).toMetricSpace
private local instance : UniformSpace Y := (realLieAlgebraNorm Y).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Y :=
  (realLieAlgebraNorm Y).toMetricSpace.toUniformSpace.toTopologicalSpace

/-- The continuous inclusion of the nested centralizer into the ambient
centralizer of the second parameter. -/
def realNestedAdjointCentralizerInclusion : W →L[ℝ] Y :=
  (nestedAdjointCentralizerInclusion t).toContinuousLinearMap

theorem adjointTransverseWeight_nested (hs : (ad ℝ L s).IsSemisimple)
    (ht : Surjective (adjointCentralizerTransverseAction s t)) (y : W) :
    adjointTransverseWeight (t : L) (realNestedAdjointCentralizerInclusion t y) =
      adjointTransverseWeight s (y : Z) * adjointTransverseWeight t y := by
  unfold adjointTransverseWeight adjointTransverseDeterminant
  change Real.sqrt |LinearMap.det (adjointCentralizerTransverseAction (t : L)
    (nestedAdjointCentralizerInclusion t y))| = _
  rw [det_adjointCentralizerTransverseAction_nested t hs ht, abs_mul, Real.sqrt_mul (abs_nonneg _)]

variable [IsKilling ℂ (ℂ ⊗[ℝ] L)] {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)}
  [H.IsCartanSubalgebra] [IsTriangularizable ℂ H (ℂ ⊗[ℝ] L)]

local notation "rootForm" => rootLineForm (IsKilling.rootSystem H)
local notation "CartanRootLines" => RootLines (IsKilling.rootSystem H)
local notation "tSelf" => (Subtype.mk t (Iff.mpr (mem_adjointCentralizer_iff t t) (lie_self t)) : W)

private theorem eventuallyEq_nestedAdjointWeight_cartan (hs : (ad ℝ L s).IsSemisimple)
    (ht : Surjective (adjointCentralizerTransverseAction s t))
    (hx : adjointTransverseDeterminant s t ≠ 0) (htx : adjointTransverseDeterminant t tSelf ≠ 0)
    (hu : (oneTensor s) ∈ H) (hv : (oneTensor (t : L)) ∈ H) (J : W →ₗ[ℝ] H)
    (hJ : ∀ y, (J y : LC) = oneTensor ((y : Z) : L))
    (hReg : ∀ i : CartanRootLines, rootForm i ⟨oneTensor (t : L), hv⟩ ≠ 0) :
    let u : H := ⟨oneTensor s, hu⟩
    ∃ a : ℂ, a ≠ 0 ∧ (fun y : W ↦ (adjointTransverseWeight t y : ℂ)) =ᶠ[𝓝 tSelf]
      fun y ↦ a * realCartanVanishingRootLineProduct u J y := by
  intro u
  let v : H := ⟨oneTensor (t : L), hv⟩
  let j := realAdjointCentralizerInclusion t
  let j' := realNestedAdjointCentralizerInclusion t
  have hty : adjointTransverseDeterminant (t : L) (j' tSelf) ≠ 0 := by
    change LinearMap.det (adjointCentralizerTransverseAction (t : L)
      (nestedAdjointCentralizerInclusion t tSelf)) ≠ 0
    rw [det_adjointCentralizerTransverseAction_nested t hs ht]
    exact mul_ne_zero hx htx
  obtain ⟨a, ha, he⟩ := eventuallyEq_adjointTransverseWeight_mul_rootLineProduct
    hu j J hJ (x := tSelf) hx
  obtain ⟨a', ha', he'⟩ :=
    eventuallyEq_adjointTransverseWeight_mul_rootLineProduct hv j' J hJ hty
  let : IsEmpty {i : CartanRootLines // rootForm i v = 0} := ⟨fun i ↦ hReg i.1 i.2⟩
  have hV (y : W) : realCartanVanishingRootLineProduct v J y = 1 := by
    unfold realCartanVanishingRootLineProduct
    exact Fintype.prod_empty _
  have hδ : ContinuousAt (fun y : W ↦ adjointTransverseWeight s (y : Z)) tSelf := by
    change ContinuousAt (adjointTransverseWeight s ∘ j) tSelf
    exact (contDiffAt_adjointTransverseWeight hx).continuousAt.comp j.continuous.continuousAt
  have hxδ : adjointTransverseWeight s t ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (abs_pos.mpr hx)
  refine ⟨a' / a, div_ne_zero ha' ha, ?_⟩
  filter_upwards [he, he', hδ.eventually_ne hxδ] with y hy hy' hn
  change (adjointTransverseWeight s (y : Z) : ℂ) * realCartanVanishingRootLineProduct u J y =
    a * ∏ i : CartanRootLines, rootForm i (J y) at hy
  change (adjointTransverseWeight (t : L) (j' y) : ℂ) *
    realCartanVanishingRootLineProduct v J y = a' * ∏ i : CartanRootLines, rootForm i (J y) at hy'
  rw [hV, mul_one, adjointTransverseWeight_nested t hs ht, Complex.ofReal_mul] at hy'
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hn)
  rw [hy']
  conv_rhs => rw [← mul_left_comm, hy]
  field_simp

set_option maxHeartbeats 600000 in
/-- The centralizer Laplacian of the transverse weight vanishes at a point
whose complexification is regular on a common Cartan with compatible forms. -/
theorem bilinFormLaplacian_adjointTransverseWeight_eq_zero_of_cartan
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hs : (ad ℝ L s).IsSemisimple) (ht : (ad ℝ Z t).IsSemisimple)
    (hx : adjointTransverseDeterminant s t ≠ 0)
    (B : LinearMap.BilinForm ℝ Z) (hB : B.Nondegenerate) (hBS : B.IsSymm)
    (hBI : B.lieInvariant Z) (bZ : Basis ι ℝ Z) (bW : Basis κ ℝ W)
    (BC : LinearMap.BilinForm ℂ LC) (hC : (BC.restrict H).Nondegenerate)
    (hCS : BC.IsSymm) (hCI : BC.lieInvariant LC) (c : Basis κ ℂ H)
    (hu : (oneTensor s) ∈ H) (hv : (oneTensor (t : L)) ∈ H) (J : W →ₗ[ℝ] H)
    (hJ : ∀ y, (J y : LC) = oneTensor ((y : Z) : L))
    (hJb : ∀ i, J (bW i) = c i)
    (hBC : ∀ v w : W, BC (J v : LC) (J w : LC) = (B (v : Z) (w : Z) : ℂ))
    (hReg : ∀ i : CartanRootLines, rootForm i ⟨oneTensor (t : L), hv⟩ ≠ 0) :
    bilinFormLaplacian B hB bZ (adjointTransverseWeight s) t = 0 := by
  let u : H := ⟨oneTensor s, hu⟩
  let B₀ : LinearMap.BilinForm ℝ W := B.restrict (W).toSubmodule
  let hB₀ := nondegenerate_restrict_adjointCentralizer B hBI hB hBS ht
  let δ := adjointTransverseWeight s
  let ε := adjointTransverseWeight t
  let π := realCartanVanishingRootLineProduct u J
  have hSurj : Surjective (adjointCentralizerTransverseAction s t) := by
    rw [← LinearMap.range_eq_top, ← LinearMap.isUnit_iff_range_eq_top,
      LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hx
  have hUnit : IsUnit (adjointCentralizerTransverseAction t tSelf) :=
    isUnit_adjointCentralizerTransverseAction_self ht
  have hε : adjointTransverseDeterminant t tSelf ≠ 0 :=
    (LinearMap.isUnit_det _ hUnit).ne_zero
  obtain ⟨a, _, he⟩ := eventuallyEq_nestedAdjointWeight_cartan t hs hSurj hx hε hu hv J hJ hReg
  let M : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (a • ContinuousLinearMap.id ℝ ℂ)
  have hεgerm : ε =ᶠ[𝓝 tSelf] M ∘ π := by
    filter_upwards [he] with y hy
    exact congrArg Complex.re hy
  have hεdgerm : (fun y : W ↦ ε y • δ (y : Z)) =ᶠ[𝓝 tSelf]
      M ∘ (fun y : W ↦ δ (y : Z) • π y) := by
    filter_upwards [hεgerm] with y hy
    change ε y = M (π y) at hy
    change ε y * δ (y : Z) = M (δ (y : Z) • π y)
    rw [map_smul, ← hy, smul_eq_mul, mul_comm]
  have hπsmooth : ContDiff ℝ 2 π := by
    unfold π realCartanVanishingRootLineProduct
    refine contDiff_prod (fun i _ ↦ ?_)
    let l : W →ₗ[ℝ] ℂ := ((rootForm i.1).restrictScalars ℝ).comp J
    exact l.toContinuousLinearMap.contDiff
  have hδ : ContDiffAt ℝ 2 δ t :=
    (contDiffAt_adjointTransverseWeight hx).of_le (by simp)
  have hδW : ContDiffAt ℝ 2 (fun y : W ↦ δ (y : Z)) tSelf := by
    change ContDiffAt ℝ 2 (δ ∘ realAdjointCentralizerInclusion t) tSelf
    exact hδ.comp tSelf (realAdjointCentralizerInclusion t).contDiff.contDiffAt
  have hπ : bilinFormLaplacian (V := W) B₀ hB₀ bW π tSelf = 0 :=
    bilinFormLaplacian_realCartanVanishingRootLineProduct bW c J B₀ hB₀ BC hC hCS hCI hJb hBC u tSelf
  have hδπ : bilinFormLaplacian (V := W) B₀ hB₀ bW (fun y : W ↦ δ (y : Z) • π y) tSelf = 0 :=
    bilinFormLaplacian_realCartanWeightedVanishingRootLineProduct bW c J B₀ hB₀ BC hC hCS hCI
      hJb hBC hu (realAdjointCentralizerInclusion t) hJ hx
  have h₁ : bilinFormLaplacian (V := W) B₀ hB₀ bW ε tSelf = 0 := by
    rw [bilinFormLaplacian_congr_at B₀ hB₀ bW hεgerm,
      bilinFormLaplacian_compCLM_at B₀ hB₀ bW hπsmooth.contDiffAt, hπ, map_zero]
  have h₂ : bilinFormLaplacian (V := W) B₀ hB₀ bW (fun y : W ↦ ε y • δ (y : Z)) tSelf = 0 := by
    have hδπSmooth : ContDiffAt ℝ 2 (fun y : W ↦ δ (y : Z) • π y) tSelf :=
      hδW.smul hπsmooth.contDiffAt
    rw [bilinFormLaplacian_congr_at B₀ hB₀ bW hεdgerm,
      bilinFormLaplacian_compCLM_at B₀ hB₀ bW hδπSmooth M, hδπ, map_zero]
  have hinv (u : Z) : ∀ᶠ z in 𝓝 t, fderiv ℝ δ z ⁅u, z⁆ = 0 := by
    filter_upwards [(contDiff_adjointTransverseDeterminant s).continuous.continuousAt.eventually_ne hx]
      with z hz
    exact fderiv_adjointTransverseWeight_lie u hz
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv hUnit.unit
  have heq : (e : _ →ₗ[ℝ] _) = adjointCentralizerTransverseAction t tSelf := hUnit.unit_spec
  have hrad := bilinFormLaplacian_adjointCentralizer_weighted B hBI hB hBS ht bZ bW e heq hδ hinv
  change bilinFormLaplacian (V := W) B₀ hB₀ bW (fun y : W ↦ ε y • δ (y : Z)) tSelf =
    ε tSelf • bilinFormLaplacian B hB bZ δ t +
      bilinFormLaplacian (V := W) B₀ hB₀ bW ε tSelf • δ t at hrad
  rw [h₂, h₁, zero_smul, add_zero, smul_eq_mul] at hrad
  exact (mul_eq_zero.mp hrad.symm).resolve_left (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hε))

end Langlands.Archimedean
