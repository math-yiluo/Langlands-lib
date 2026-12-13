import Langlands.Representation.RealReductive.InverseCayleySliceWeights
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Langlands.Algebra.LieEnvelopingEquiv
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
local notation "S" => (𝔱.toSubmodule ⊓ R.pSpace)
open Filter _root_.Topology
variable {R} {α : 𝔱 →ₗ[ℝ] ℂ}

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- At the given Cartan element, every root with character one kills
the tangent directions and detects the normal. -/
def IsCartanWallChart (b : R.cartanSubgroup 𝔱) (j : Z →ₗ[ℝ] 𝔱) (N : 𝔱) : Prop :=
  ∀ β, R.IsCartanRoot 𝔱 β → (R.cartanRootCharacter 𝔱 β b : ℂ) = 1 →
    (∀ z, β (j z) = 0) ∧ β N ≠ 0

theorem IsCartanWallChart.regular {b : R.cartanSubgroup 𝔱} {j : Z →ₗ[ℝ] 𝔱} {N : 𝔱}
    (hw : R.IsCartanWallChart b j N) (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱) :
    ∀ᶠ p in 𝓝 (0 : Z × ℝ), p.2 ≠ 0 →
      R.IsRegular ((b : G) * R.cartanSlice 𝔱 (j p.1 + p.2 • N)) := by
  let y (p : Z × ℝ) := j p.1 + p.2 • N
  have hj := j.continuous_of_finiteDimensional
  have hy : Continuous y := by unfold y; fun_prop
  have hy₀ : y 0 = 0 := by simp [y]
  suffices ∀ᶠ p in 𝓝 (0 : Z × ℝ), ∀ β, R.IsCartanRoot 𝔱 β → p.2 ≠ 0 →
      (R.cartanRootCharacter 𝔱 β b : ℂ) * Complex.exp (β (y p)) ≠ 1 by
    filter_upwards [this] with p hp hn
    exact (isRegular_mul_cartanSlice_iff h₀ ht b (y p)).mpr (fun β hb => hp β hb hn)
  refine (finite_cartanRoots ht.1).eventually_all.mpr ?_
  intro β hb
  have hβ := β.continuous_of_finiteDimensional.comp hy
  by_cases he : (R.cartanRootCharacter 𝔱 β b : ℂ) = 1
  · obtain ⟨hz, hn⟩ := hw β hb he
    have hs : ‖β (y 0)‖ < 2 * Real.pi := by simp [hy₀, Real.pi_pos]
    filter_upwards [hβ.norm.continuousAt.eventually (gt_mem_nhds hs)] with p hp ht' heq
    rw [he, one_mul] at heq
    have h := eq_zero_of_exp_eq_one_of_norm_lt hp heq
    change β (j p.1 + p.2 • N) = 0 at h
    rw [map_add, hz, zero_add, map_smul] at h
    exact smul_ne_zero ht' hn h
  have hc : Continuous (fun p => (R.cartanRootCharacter 𝔱 β b : ℂ) * Complex.exp (β (y p))) :=
    continuous_const.mul (Complex.continuous_exp.comp hβ)
  exact (hc.continuousAt.eventually_ne (show (R.cartanRootCharacter 𝔱 β b : ℂ) *
    Complex.exp (β (y 0)) ≠ 1 by simpa [hy₀] using he)).mono fun _ h _ => h

open private complexLie_re_add_im from Langlands.Representation.RealReductive.CompactCartanRootNegationProof

private theorem cartanRoot_zero_of_fixed_central (ht : R.IsThetaStableCartan 𝔱)
    {b : R.cartanSubgroup 𝔱} (ha : R.IsCartanRoot 𝔱 α) (he : (R.cartanRootCharacter 𝔱 α b : ℂ) = 1)
    (X : 𝔱) (hx : ∀ Y ∈ R.fixedSubalgebra (b : G), ⁅(X : R.lieAlgebra), Y⁆ = 0) : α X = 0 := by
  obtain ⟨Y, hy, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha.2
  have hf := complexAdjoint_eq_cartanRootCharacter_smul ht ha b hy
  rw [he, one_smul] at hf
  have hY : Y = (1 : ℂ) ⊗ₜ[ℝ] R.complexLieAlgebraCoefficient Complex.reLm Y +
      Complex.I ⊗ₜ[ℝ] R.complexLieAlgebraCoefficient Complex.imLm Y := complexLie_re_add_im R Y
  rw [hY, map_add, R.complexAdjoint_tmul, R.complexAdjoint_tmul] at hf
  have hU := R.mem_fixedSubalgebra.mpr (show R.adjoint (b : G) (R.complexLieAlgebraCoefficient Complex.reLm Y) = _
    from by simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hf)
  have hV := R.mem_fixedSubalgebra.mpr (show R.adjoint (b : G) (R.complexLieAlgebraCoefficient Complex.imLm Y) = _
    from by simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hf)
  have h := (R.mem_cartanRootSpace 𝔱).mp hy X
  have hz : α X • Y = 0 := by
    rw [← h, hY, LieRing.lie_add, LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      hx _ hU, hx _ hV, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  exact (smul_eq_zero.mp hz).resolve_right hn

namespace RealCartanRootTriple
variable (P : R.RealCartanRootTriple 𝔱 α) {b : R.cartanSubgroup 𝔱}

theorem isCartanWallChart_split (ha : R.IsRealCartanRoot 𝔱 α) (hb : IsRankOneCartanWall α b) :
    R.IsCartanWallChart b (rankOneRootKernel α).subtype P.coroot := by
  have hz (z : rankOneRootKernel α) : α z.val = 0 := Complex.ext z.property (ha.2 _)
  have hn : α P.coroot ≠ 0 := by
    intro h
    have he := P.coroot_value
    rw [h, Complex.zero_re] at he
    norm_num at he
  intro β hβ he
  rcases (hb β hβ).mp he with rfl | rfl
  · exact ⟨hz, hn⟩
  exact ⟨fun z => neg_eq_zero.mpr (hz z), neg_ne_zero.mpr hn⟩

theorem isCartanWallChart_compact (ht : R.IsThetaStableCartan 𝔱)
    (ha : R.IsRealCartanRoot 𝔱 α) (hb : IsRankOneCartanWall α b)
    {b' : R.cartanSubgroup (P.inverseCayleyCartan ht.1)} (he : (b' : G) = (b : G)) :
    R.IsCartanWallChart b' (P.inverseCayleyTangent ht.1) (P.inverseCayleyNormal ht.1) := by
  intro β hβ h
  have hz (z : rankOneRootKernel α) : β (P.inverseCayleyTangent ht.1 z) = 0 := by
    apply cartanRoot_zero_of_fixed_central (P.isThetaStableCartan_inverseCayleyCartan ht) hβ h
    intro Y hy
    rw [he] at hy
    exact congrArg Subtype.val (P.rankOneRootKernelInclusion_lie_eq_zero ht ha hb z ⟨Y, hy⟩)
  refine ⟨hz, fun hn => hβ.1 ?_⟩
  ext1 X
  obtain ⟨W, hw, c, hc⟩ := (P.mem_inverseCayleyCartan ht.1 X).mp X.property
  have he' : X = P.inverseCayleyTangent ht.1 ⟨W, hw⟩ + c • P.inverseCayleyNormal ht.1 :=
    Subtype.ext hc
  rw [he', map_add, map_smul, hz, hn, smul_zero, zero_add, LinearMap.zero_apply]

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
