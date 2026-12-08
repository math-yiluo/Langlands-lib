import Langlands.Analysis.ManifoldDistributionDifferentiation
import Langlands.Geometry.Manifold.BoundarylessConjugationSlice
import Langlands.Representation.Archimedean.HarishChandraTemperedCharacterDensity

/-! # Infinitesimal conjugation invariance for distributions on Lie groups -/

noncomputable section

open Function Set Filter Langlands.Analysis Langlands.Geometry.Manifold
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- The tangent of the conjugation orbit at `g`, in the direction of a tangent
vector at the identity of the conjugating group. -/
def conjugationTangent (X : GroupLieAlgebra I G) (g : G) : TangentSpace I g :=
  mfderiv I I (fun a : G ↦ a * g * a⁻¹) 1 X

variable [I.Boundaryless] [T2Space G]

omit [I.Boundaryless] in
private theorem exists_compact_chart_support_conjugation (x : G) {a : ℝ → G}
    (ha : Continuous a) (ha0 : a 0 = 1) (f : ManifoldTestFunction I G)
    (hf : tsupport (f : G → ℂ) ⊆ (extChartAt I x).source) :
    ∃ (r : ℝ) (K : TopologicalSpace.Compacts E)
      (_ : 0 < r) (_ : (K : Set E) ⊆ (extChartAt I x).target),
      ∀ t ∈ Metric.ball (0 : ℝ) r,
        tsupport (conjugateManifoldTest I (a t) f : G → ℂ) ⊆
          (extChartAt I x).symm '' (K : Set E) := by
  let e := extChartAt I x
  let S := tsupport (f : G → ℂ)
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let q (p : ℝ × G) : G := (a p.1)⁻¹ * p.2 * a p.1
  have hq : Continuous q :=
    ((ha.comp continuous_fst).inv.mul continuous_snd).mul (ha.comp continuous_fst)
  have hst : ({0} : Set ℝ) ×ˢ S ⊆ q ⁻¹' e.source := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    change t = 0 at ht
    subst t
    change (a 0)⁻¹ * y * a 0 ∈ e.source
    simpa only [ha0, inv_one, one_mul, mul_one] using hf hy
  obtain ⟨U, V, hU, _, h₀, hS, hUV⟩ := generalized_tube_lemma isCompact_singleton
    f.hasCompactSupport.isCompact ((isOpen_extChartAt_source x).preimage hq) hst
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU (0 : ℝ) (h₀ (mem_singleton _))
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  let L := q '' (Metric.closedBall (0 : ℝ) r ×ˢ S)
  have hL : IsCompact L :=
    ((isCompact_closedBall (0 : ℝ) r).prod f.hasCompactSupport.isCompact).image hq
  have hLs : L ⊆ e.source := by
    rintro _ ⟨p, ⟨ht, hy⟩, rfl⟩
    exact hUV ⟨hδU (Metric.closedBall_subset_ball (half_lt_self hδ) ht), hS hy⟩
  let K : TopologicalSpace.Compacts E :=
    ⟨e '' L, hL.image_of_continuousOn ((continuousOn_extChartAt x).mono hLs)⟩
  have hKt : (K : Set E) ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_source (hLs hp)
  refine ⟨r, K, hr, hKt, fun t ht ↦ closure_minimal ?_
    (ManifoldTestFunction.isCompact_chartTestSupport I x K hKt).isClosed⟩
  intro p hp
  let y := a t * p * (a t)⁻¹
  have hy : y ∈ S := subset_tsupport _ hp
  have hqeq : q (t, y) = p := by
    change (a t)⁻¹ * (a t * p * (a t)⁻¹) * a t = p
    group
  have hpL : p ∈ L := ⟨(t, y), ⟨Metric.ball_subset_closedBall ht, hy⟩, hqeq⟩
  exact ⟨e p, mem_image_of_mem e hpL, e.left_inv (hLs hpL)⟩

variable [FiniteDimensional ℝ E]

private theorem exists_smooth_identityCurve (X : E) :
    ∃ a : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) I ∞ a ∧ a 0 = 1 ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I a 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight X) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P : Submodule ℝ E := ⊤
  let v : P := ⟨X, Submodule.mem_top⟩
  let L : ℝ →L[ℝ] P := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let a : ℝ → G := subspaceParameterProduct I P ∘ L
  have hL : L 0 = 0 := map_zero L
  have ha0 : a 0 = 1 := by
    change subspaceParameterProduct I P (L 0) = (1 : G)
    rw [hL, subspaceParameterProduct_zero]
  refine ⟨a, (contMDiff_subspaceParameterProduct I P).comp L.contDiff.contMDiff, ha0, ?_⟩
  have hd : HasMFDerivAt 𝓘(ℝ, P) I (subspaceParameterProduct I P : P → G) (L 0) P.subtypeL := by
    rw [hL]
    exact hasMFDerivAt_subspaceParameterProduct I P
  refine (hd.comp 0 L.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
  apply ContinuousLinearMap.ext
  intro t
  rfl

variable {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ}

/-- Conjugation invariance of a distribution implies that it annihilates the
infinitesimal conjugation derivative of each test whose support lies inside a chart. -/
theorem IsConjugationInvariantDistribution.exists_conjugationDerivativeTest
    (hD : IsConjugationInvariantDistribution I D) (x : G) (X : GroupLieAlgebra I G)
    (f : ManifoldTestFunction I G) (hf : tsupport (f : G → ℂ) ⊆ (extChartAt I x).source) :
    ∃ df : ManifoldTestFunction I G, D df = 0 ∧
      ∀ g, (df : G → ℂ) g = mfderiv I 𝓘(ℝ, ℂ) (f : G → ℂ) g (conjugationTangent I X g) := by
  obtain ⟨a, ha, ha0, haD⟩ := exists_smooth_identityCurve I (G := G) X
  obtain ⟨r, K, hr, hK, hs⟩ :=
    exists_compact_chart_support_conjugation I x ha.continuous ha0 f hf
  let F (t : ℝ) := conjugateManifoldTest I (a t) f
  have ha' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × G ↦ a p.1) :=
    ha.comp contMDiff_fst
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × G ↦ (F p.1 : G → ℂ) p.2) :=
    f.contMDiff.comp ((ha'.mul contMDiff_snd).mul ha'.inv)
  obtain ⟨df, hdf, hd⟩ := hD.1.exists_derivativeTest_of_constant I x hK hr F hF hs
    (fun t _ ↦ (hD.2 (a t) f).trans (hD.2 (a 0) f).symm)
  refine ⟨df, hdf, fun y ↦ ?_⟩
  let c (g : G) := g * y * g⁻¹
  have hc : ContMDiff I I ∞ c := (contMDiff_id.mul contMDiff_const).mul contMDiff_id.inv
  have hcy : c (a 0) = y := by simp [c, ha0]
  have hcD : HasMFDerivAt I I c (a 0)
      (mfderiv I I c 1) := by
    rw [ha0]
    exact (hc.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hfD : HasMFDerivAt I 𝓘(ℝ, ℂ) (f : G → ℂ) (c (a 0))
      (mfderiv I 𝓘(ℝ, ℂ) (f : G → ℂ) y) := by
    rw [hcy]
    exact (f.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h := (hfD.comp 0 (hcD.comp 0 haD)).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun t ↦ (F t : G → ℂ) y) _ 0 at h
  have he := (hd y).unique h
  change (df : G → ℂ) y =
    mfderiv I 𝓘(ℝ, ℂ) (f : G → ℂ) y
      (mfderiv I I c 1 (((ContinuousLinearMap.id ℝ ℝ).smulRight X) 1)) at he
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] at he
  exact he

end Langlands.Archimedean
