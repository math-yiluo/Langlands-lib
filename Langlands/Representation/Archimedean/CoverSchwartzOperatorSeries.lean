import Langlands.Analysis.Meromorphic.AnalyticSystems
import Langlands.Analysis.SeveralComplex.CartanCube.Holomorphy
import Langlands.Representation.Archimedean.CoverSchwartzSeries
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Joint continuity and weak holomorphy of a Schwartz operator series -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Function Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.RealReductive
  Filter MeasureTheory Set
open scoped Manifold _root_.Topology

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] (p : E →* G)
  [MeasurableSpace E] (μ : Measure E)

local notation "Dir" => R.lieAlgebra ⊕ R.lieAlgebra
local notation "S" => CoverSchwartzSpace R p μ
local notation "O" => coverSchwartzOrbitDerivative R p μ
local notation "L" => coverSchwartzDerivativeCLM R p μ

/-- The norm of one weighted mixed derivative is a Schwartz seminorm. -/
def coverSchwartzSeminorm : SeminormFamily ℂ S (List Dir × ℕ) :=
  fun j => (normSeminorm ℂ (Lp ℂ 1 μ)).comp (L j.1 j.2).toLinearMap

/-- The weighted mixed derivative seminorms generate the cover Schwartz topology. -/
theorem withSeminorms_coverSchwartzSpace : WithSeminorms (coverSchwartzSeminorm R p μ) := by
  let t (j : List Dir × ℕ) := TopologicalSpace.induced (L j.1 j.2) inferInstance
  have h (j : List Dir × ℕ) :
      WithSeminorms (topology := t j) (fun _ : Unit => coverSchwartzSeminorm R p μ j) :=
    (L j.1 j.2).toLinearMap.withSeminorms_induced (norm_withSeminorms ℂ (Lp ℂ 1 μ))
  apply (coverSchwartzSeminorm R p μ).withSeminorms_iff_topologicalSpace_eq_iInf.2
  change (⨅ w : List Dir, ⨅ m : ℕ, t (w, m)) = _
  rw [← iInf_prod]
  exact iInf_congr fun j => by
    simpa only [iInf_const] using WithSeminorms.topologicalSpace_eq_iInf (t := t j) (h j)

variable [μ.IsOpenPosMeasure]

/-- With an open-positive measure, continuous Schwartz functions are separated
by their unweighted `L¹` coordinate. -/
theorem t2Space_coverSchwartzSpace : T2Space S := by
  refine T2Space.of_injective_continuous (f := L [] 0) ?_ (L [] 0).continuous
  have hcoe (f : S) : (L [] 0 f : E → ℂ) =ᵐ[μ] f.val := by
    change (coverSchwartzDerivative R p μ [] 0 f : E → ℂ) =ᵐ[μ] f.val
    simpa [coverSchwartzOrbitDerivative, coverWeightedDerivative, coverLeftRightOrbit,
      iteratedRightDerivative, coverSchwartzDerivative] using
      (MemLp.coeFn_toLp ((coverSchwartzOrbitDerivative_spec R p μ f).2.2 [] 0))
  have hcont (f : S) : Continuous f.val := by
    simpa [coverSchwartzOrbitDerivative, iteratedRightDerivative, coverLeftRightOrbit,
      Function.comp_def] using
      ((coverSchwartzOrbitDerivative_spec R p μ f).1 []).comp
        (continuous_const.prodMk continuous_id : Continuous fun g : E => ((1 : E), g))
  intro f g h
  apply Subtype.ext
  exact Measure.eq_of_ae_eq ((hcoe f).symm.trans (h ▸ hcoe g)) (hcont f) (hcont g)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

set_option synthInstance.maxHeartbeats 140000 in
/-- A series of linear Schwartz corrections with geometric bounds at every
orbit word and weighted `L¹` coordinate defines a jointly continuous, weakly
holomorphic operator family on its open parameter domain. -/
theorem exists_hasSum_coverSchwartzOperatorSeries {U : Set Z} (hU : IsOpen U)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (f : ℕ → Z → X →ₗ[ℂ] S)
    (hcont : ∀ n, ContinuousOn (fun x : Z × X => f n x.1 x.2) (U ×ˢ univ))
    (hhol : ∀ n u, IsHolomorphicOn 𝓘(ℂ, Z) (fun ν => f n ν u) U)
    (hbound : ∀ w m, ∃ a : X → ℝ, Continuous a ∧ ∀ ν ∈ U, ∀ n u,
      (∀ y, ‖O (f n ν u) w y‖ ≤ r ^ n * a u) ∧ ‖L w m (f n ν u)‖ ≤ r ^ n * a u) :
    ∃ F : Z → X →L[ℂ] S,
      ContinuousOn (fun x : Z × X => F x.1 x.2) (U ×ˢ univ) ∧
      (∀ u, IsHolomorphicOn 𝓘(ℂ, Z) (fun ν => F ν u) U) ∧
      ∀ ν ∈ U, ∀ u, HasSum (fun n => f n ν u) (F ν u) := by
  classical
  let : T2Space S := t2Space_coverSchwartzSpace R p μ
  choose a ha hle using hbound
  have hs : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr hr₁
  have hex (ν : Z) (hν : ν ∈ U) (u : X) : ∃ v, HasSum (fun n => f n ν u) v := by
    refine ⟨_, hasSum_coverSchwartzSeries R p μ (fun n => f n ν u)
      (fun w n => r ^ n * a w 0 u) (fun w => hs.mul_right _) ?_ ?_⟩
    · exact fun w n y => (hle w 0 ν hν n u).1 y
    · exact fun w m => (hs.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => (hle w m ν hν n u).2)
  let F (ν : Z) (u : X) : S := if hν : ν ∈ U then (hex ν hν u).choose else 0
  have hF (ν : Z) (hν : ν ∈ U) (u : X) : HasSum (fun n => f n ν u) (F ν u) := by
    simpa only [F, dite_eq_left hν] using (hex ν hν u).choose_spec
  have hcoord (w : List Dir) (m : ℕ) :
      ContinuousOn (fun x : Z × X => L w m (F x.1 x.2)) (U ×ˢ univ) := by
    intro x hx
    let W := {y : Z × X | a w m y.2 < a w m x.2 + 1}
    have hxW : x ∈ W := by
      change a w m x.2 < a w m x.2 + 1
      exact lt_add_of_pos_right _ one_pos
    have hW : W ∈ 𝓝 x :=
      (isOpen_lt ((ha w m).comp continuous_snd) continuous_const).mem_nhds hxW
    rw [← continuousWithinAt_inter hW]
    have hsum : ContinuousOn (fun x : Z × X => ∑' n, L w m (f n x.1 x.2))
        ((U ×ˢ univ) ∩ W) :=
      continuousOn_tsum (fun n => (L w m).continuous.comp_continuousOn
        ((hcont n).mono inter_subset_left))
        (hs.mul_right (a w m x.2 + 1)) fun n y hy =>
          ((hle w m y.1 hy.1.1 n y.2).2).trans
            (mul_le_mul_of_nonneg_left (le_of_lt hy.2) (pow_nonneg hr _))
    exact (hsum.congr fun y hy => ((hF y.1 hy.1.1 y.2).mapL (L w m)).tsum_eq.symm)
      x ⟨hx, hxW⟩
  have hjoint : ContinuousOn (fun x : Z × X => F x.1 x.2) (U ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_into_coverSchwartzSpace_iff R p μ _).2 fun w m =>
      continuousOn_iff_continuous_domRestrict.1 (hcoord w m)
  have hweak (u : X) : IsHolomorphicOn 𝓘(ℂ, Z) (fun ν => F ν u) U := by
    intro ℓ
    rw [mdifferentiableOn_iff_differentiableOn]
    let q := (normSeminorm ℂ ℂ).comp ℓ.toLinearMap
    obtain ⟨t, B, _, hB⟩ := q.bound_sum_of_continuous (withSeminorms_coverSchwartzSpace R p μ)
      ℓ.continuous.norm
    have hnorm (ν : Z) (hν : ν ∈ U) (n : ℕ) :
        ‖ℓ (f n ν u)‖ ≤ r ^ n * ((B : ℝ) * ∑ j ∈ t, a j.1 j.2 u) := by
      calc
        _ ≤ (B : ℝ) * ∑ j ∈ t, ‖L j.1 j.2 (f n ν u)‖ := by
          let v := f n ν u
          have hv := hB v
          change ‖ℓ v‖ ≤ (B • ∑ j ∈ t, coverSchwartzSeminorm R p μ j) v at hv
          rw [smul_apply, NNReal.smul_def, smul_eq_mul] at hv
          change _ ≤ (B : ℝ) * (FunLike.coeAddMonoidHom (Seminorm ℂ S) S ℝ
            (∑ j ∈ t, coverSchwartzSeminorm R p μ j)) v at hv
          simp only [map_sum, Finset.sum_apply, FunLike.coeAddMonoidHom_apply] at hv
          exact hv
        _ ≤ (B : ℝ) * ∑ j ∈ t, r ^ n * a j.1 j.2 u :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hle j.1 j.2 ν hν n u).2) B.2
        _ = _ := by rw [← Finset.mul_sum]; ring
    have hunif := tendstoUniformlyOn_tsum (f := fun n ν => ℓ (f n ν u))
      (hs.mul_right ((B : ℝ) * ∑ j ∈ t, a j.1 j.2 u)) fun n ν hν => hnorm ν hν n
    exact SeveralComplex.CartanCube.differentiableOn_of_tendstoUniformlyOn hU
      (fun t => DifferentiableOn.fun_sum fun n _ => mdifferentiableOn_iff_differentiableOn.1
        (hhol n u ℓ)) (hunif.congr_right fun ν hν => ((hF ν hν u).mapL ℓ).tsum_eq)
  let A (ν : Z) : X →L[ℂ] S := if hν : ν ∈ U then
    { toFun := F ν
      map_add' v w := (hF ν hν (v + w)).unique
        (by simpa only [map_add] using (hF ν hν v).add (hF ν hν w))
      map_smul' c v := (hF ν hν (c • v)).unique
        (by simpa only [map_smul, RingHom.id_apply] using (hF ν hν v).const_smul c)
      cont := continuousOn_univ.1 (hjoint.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hν, mem_univ _⟩)) }
    else 0
  have hA (ν : Z) (hν : ν ∈ U) (u : X) : A ν u = F ν u := by
    simp only [A, dite_eq_left hν]
    rfl
  exact ⟨A, hjoint.congr (fun x hx => hA x.1 hx.1 x.2),
    fun u ℓ => mdifferentiableOn_iff_differentiableOn.2
      ((mdifferentiableOn_iff_differentiableOn.1 (hweak u ℓ)).congr
        fun ν hν => congrArg ℓ (hA ν hν u)), fun ν hν u => hA ν hν u ▸ hF ν hν u⟩

end Langlands.Archimedean
