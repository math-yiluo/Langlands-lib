import Langlands.Representation.RealReductive.AdjointExponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-! # The fixed space of a small exponential -/

noncomputable section

set_option autoImplicit false

open Filter LieAlgebra LinearMap ContinuousLinearMap NormedSpace
open scoped Topology

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- The adjoint endomorphism minus the identity, whose kernel is the fixed subalgebra. -/
def adjointDifference (g : G) : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra :=
  (R.adjoint g).toLinearMap - 1

@[simp] theorem adjointDifference_apply (g : G) (Y : R.lieAlgebra) :
    R.adjointDifference g Y = R.adjoint g Y - Y := rfl

/-- The fixed subalgebra is the kernel of the adjoint endomorphism minus the identity. -/
theorem ker_adjointDifference (g : G) :
    ker (R.adjointDifference g) = (R.fixedSubalgebra g).toSubmodule := by
  ext Y
  simp [R.mem_fixedSubalgebra, sub_eq_zero]

private theorem ker_range_eq_of_bijective_on_complement {E : Type*}
    [AddCommGroup E] [Module ℝ E] {W K : Submodule ℝ E} (hc : IsCompl W K)
    (T : Module.End ℝ E) (hK : ∀ k ∈ K, T k = 0)
    (S : W → W) (hS : ∀ w : W, (S w : E) = T w) (hS₀ : S 0 = 0)
    (hbij : Function.Bijective S) : ker T = K ∧ range T = W := by
  have hdecomp (y : E) : ∃ w : W, ∃ k : K, (w : E) + k = y := by
    apply Submodule.mem_sup'.mp
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  constructor
  · apply le_antisymm ?_ (fun _ hy => mem_ker.mpr (hK _ hy))
    intro y hy
    obtain ⟨w, k, rfl⟩ := hdecomp y
    have hw : (S w : E) = 0 := by
      rw [hS]
      simpa only [map_add, hK _ k.property, add_zero] using mem_ker.mp hy
    have hw0 : w = 0 := hbij.1 ((Subtype.ext hw).trans hS₀.symm)
    simpa only [hw0, Submodule.coe_zero, zero_add] using k.property
  · apply le_antisymm
    · rintro y ⟨z, rfl⟩
      obtain ⟨w, k, rfl⟩ := hdecomp z
      rw [map_add, hK _ k.property, add_zero, ← hS]
      exact (S w).property
    · intro y hy
      obtain ⟨w, hw⟩ := hbij.2 ⟨y, hy⟩
      exact ⟨w, (hS w).symm.trans (congrArg Subtype.val hw)⟩

private theorem adjoint_exp_smul_eq_self (X Y : R.lieAlgebra)
    (h : ⁅X, Y⁆ = 0) (t : ℝ) : R.adjoint (R.exp (t • X)) Y = Y := by
  apply (R.adjoint_eq_self_iff_commute _ _).mpr
  have hcomm : Commute (X : A) (Y : A) := sub_eq_zero.mp (congrArg Subtype.val h)
  rw [R.coe_toUnits_exp, SetLike.val_smul]
  exact (hcomm.smul_left t).exp_left

private local instance : IsTopologicalRing (R.lieAlgebra →L[ℝ] R.lieAlgebra) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := ↥R.lieAlgebra)).toNonUnitalSeminormedRing

private theorem tendsto_slope_exp_smul_zero {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (D : B) :
    Tendsto (slope (fun t : ℝ => NormedSpace.exp (t • D)) 0) (𝓝[≠] 0) (𝓝 D) := by
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • D)) D 0 := by
    simpa only [zero_smul ℝ D, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const D (0 : ℝ)
  exact hd.tendsto_slope

set_option maxHeartbeats 250000 in
/-- If the adjoint range and kernel of `X` are complementary, then passing from `ad X`
to `Ad(exp(tX)) - 1` preserves both subspaces for all sufficiently small nonzero `t`. -/
theorem eventually_ker_range_adjointDifference_exp_smul (X : R.lieAlgebra)
    (hc : IsCompl (range (LieAlgebra.ad ℝ R.lieAlgebra X)) (ker (LieAlgebra.ad ℝ R.lieAlgebra X))) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ker (R.adjointDifference (R.exp (t • X))) = ker (LieAlgebra.ad ℝ R.lieAlgebra X) ∧
      range (R.adjointDifference (R.exp (t • X))) = range (LieAlgebra.ad ℝ R.lieAlgebra X) := by
  let E := R.lieAlgebra
  let D := LieAlgebra.ad ℝ E X
  let W := range D
  let K := ker D
  let p := (W.projectionOnto K hc).toContinuousLinearMap
  let T (t : ℝ) := R.adjointDifference (R.exp (t • X))
  have hp (w : W) : p (w : E) = w := Submodule.projectionOnto_apply_left hc w
  have hK (t : ℝ) {y : E} (hy : y ∈ K) : T t y = 0 := by
    rw [adjointDifference_apply, R.adjoint_exp_smul_eq_self X y (mem_ker.mp hy), sub_self]
  have hW (t : ℝ) (w : W) : T t (w : E) ∈ W := by
    refine W.sub_mem ?_ w.property
    obtain ⟨y, hy⟩ := w.property
    refine ⟨R.adjoint (R.exp (t • X)) y, ?_⟩
    rw [← hy]
    change ⁅X, R.adjoint (R.exp (t • X)) y⁆ = R.adjoint (R.exp (t • X)) ⁅X, y⁆
    rw [R.adjoint_lie, R.adjoint_exp_smul_eq_self X X (lie_self X)]
  let L : (E →L[ℝ] E) →L[ℝ] (W →L[ℝ] W) :=
    (compL ℝ W E W p).comp ((compL ℝ W E E).flip W.subtypeL)
  let B (t : ℝ) := NormedSpace.exp (t • R.continuousAd X)
  have hB (t : ℝ) (w : W) : L (B t - 1) w = p (T t w) := by
    have hs : R.continuousAd (t • X) = t • R.continuousAd X := by
      apply ContinuousLinearMap.ext
      intro y
      exact smul_lie t X y
    have he := R.adjoint_exp_apply (t • X) (w : E)
    rw [hs] at he
    change p (NormedSpace.exp (t • R.continuousAd X) w - w) =
      p (R.adjoint (R.exp (t • X)) w - w)
    rw [he]
  have hB0 : B 0 = 1 := by
    change NormedSpace.exp ((0 : ℝ) • R.continuousAd X) = 1
    rw [zero_smul ℝ (R.continuousAd X), NormedSpace.exp_zero]
  have hD (w : W) : (L (R.continuousAd X) w : E) = D w := by
    exact congrArg Subtype.val (hp (⟨D w, ⟨w, rfl⟩⟩ : W))
  have hi : Function.Injective (L (R.continuousAd X)) := by
    apply (injective_iff_map_eq_zero (L (R.continuousAd X))).mpr
    intro w hw
    apply Subtype.ext
    have hk : (w : E) ∈ K := mem_ker.mpr (by rw [← hD, hw]; rfl)
    exact Submodule.disjoint_def.mp hc.disjoint _ w.property hk
  have hu : IsUnit (L (R.continuousAd X)) :=
    ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi, LinearMap.surjective_of_injective hi⟩
  have hlim : Tendsto (slope B 0) (𝓝[≠] 0) (𝓝 (R.continuousAd X)) :=
    tendsto_slope_exp_smul_zero (R.continuousAd X)
  have hUnits : IsOpen {S : W →L[ℝ] W | IsUnit S} := Units.isOpen (R := W →L[ℝ] W)
  have hm : L (R.continuousAd X) ∈ {S : W →L[ℝ] W | IsUnit S} := hu
  have hs : ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsUnit (L (slope B 0 t)) :=
    (L.continuous.continuousAt.tendsto.comp hlim).eventually (hUnits.mem_nhds hm)
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hs, hn] with t ht ht0
  let S : W →L[ℝ] W := L (slope B 0 t)
  have hS_apply (w : W) : S w = t⁻¹ • p (T t w) := by
    change (L (slope B 0 t)) w = _
    rw [slope_def_module, sub_zero, hB0, map_smul, _root_.smul_apply, hB]
  have hrestrict (w : W) : ((t • S w : W) : E) = T t w := by
    rw [hS_apply, smul_inv_smul₀ ht0]
    exact congrArg Subtype.val (hp (⟨T t w, hW t w⟩ : W))
  have hbij : Function.Bijective S := ContinuousLinearMap.isUnit_iff_bijective.mp ht
  exact ker_range_eq_of_bijective_on_complement hc (T t) (fun _ hk => hK t hk)
    (fun w => t • S w) hrestrict (by rw [map_zero, smul_zero])
    ((DistribMulAction.toLinearEquiv ℝ W (Units.mk0 t ht0)).bijective.comp hbij)

end Langlands.RealReductive.RealReductiveGroup
