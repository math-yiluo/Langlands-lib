import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Smoothness from compact-uniform limits of Lie derivatives -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- A compact-uniform limit of an entire family closed under right Lie
derivatives is smooth and satisfies the same derivative identities. -/
def CompactUniformLieDerivativeLimitStatement : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI := R.expChartedSpace
  ∀ (ι : Type x) (A : ℝ → ι → G → ℂ) (F : ι → G → ℂ)
    (step : R.lieAlgebra → ι → ι),
    (∀ t i, Continuous (A t i)) →
    (∀ t i X g, HasDerivAt (fun s : ℝ => A t i (g * R.exp (s • X))) (A t (step X i) g) 0) →
    (∀ i (K : Set G), IsCompact K → TendstoUniformlyOn (fun t => A t i) (F i) atTop K) →
    (∀ i, ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (F i)) ∧
      ∀ i X g, HasDerivAt (fun s : ℝ => F i (g * R.exp (s • X))) (F (step X i) g) 0

theorem compactUniformLieDerivativeLimit : CompactUniformLieDerivativeLimitStatement.{u, v, x} R := by
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := moduleNormedRing_completeSpace 𝔸
  let _ := R.expChartedSpace
  let _ := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  intro ι A F step hAc hAd hlim
  have hFc (i : ι) : Continuous (F i) :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mpr (hlim i)).continuous
      (Frequently.of_forall fun t => hAc t i)
  have hFd (i : ι) (X : R.lieAlgebra) (g : G) :
      HasDerivAt (fun s : ℝ => F i (g * R.exp (s • X))) (F (step X i) g) 0 := by
    let c (s : ℝ) := g * R.exp (s • X)
    let I := Set.Ioo (-1 : ℝ) 1
    let J := Set.Icc (-1 : ℝ) 1
    have hc : Continuous c := (R.continuous_mul_exp_smul X).comp
      (continuous_const.prodMk continuous_id)
    have hcomp (j : ι) : TendstoUniformlyOn (fun t s => A t j (c s)) (fun s => F j (c s)) atTop I :=
      ((hlim j (c '' J) (isCompact_Icc.image hc)).comp c).mono
        (fun s hs => ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩)
    have hd := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hcomp (step X i))
      (Eventually.of_forall fun t s _ => R.hasDerivAt_mul_exp_smul (hAd t i X) g s)
      (fun s hs => (hcomp i).tendsto_at hs) (x := 0) (by simp)
    simpa only [c, zero_smul, R.exp_zero, mul_one] using hd
  exact ⟨fun i => R.contMDiff_of_hasDerivAt_exp F step hFc hFd i, hFd⟩

end Langlands.RealReductive.RealReductiveGroup
