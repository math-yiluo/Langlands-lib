import Langlands.Stabilization.Geometric.HeckeCompactAverage
import Langlands.Stabilization.Geometric.UnipotentParabolicLevels

/-! # Interpolation on finite subsets of the geometric height domain -/

noncomputable section
open Langlands.Global Langlands.CompactRepresentativeWeights
open Langlands.Analysis.CompactHeightAverage MeasureTheory MeasureTheory.Measure Topology Set Filter
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace GeometricTests.ArchCompact

section Moments

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsHaarMeasure]
    {ι : Type v} (a : ι → C(P, ℂ))

/-- Pair a finite translation weight with each member of the family. -/
def moments : ↥(finiteWeights (K := P)) →ₗ[ℂ] (ι → ℂ) where
  toFun b i := weightCLM μ (a i) b.val
  map_add' b c := funext fun i => map_add (weightCLM μ (a i)) b.val c.val
  map_smul' z b := funext fun i => map_smul (weightCLM μ (a i)) z b.val

private theorem moments_apply (b : ↥(finiteWeights (K := P))) (i : ι) :
    moments μ a b i = ∫ k, b.val k * a i k ∂μ := by
  change weightCLM μ (a i) b.val = _
  rw [weightCLM_apply]
  simp_rw [mul_comm (a i _) (b.val _)]

variable [Fintype ι]

private theorem moments_integral (b : ↥(finiteWeights (K := P))) (L : (ι → ℂ) →L[ℂ] ℂ) :
    (∫ k, b.val k * L (fun i => a i k) ∂μ) = L (moments μ a b) := by
  let g := fun k => b.val k • (fun i => a i k)
  have h : Continuous g := b.val.continuous.smul (continuous_pi fun i => (a i).continuous)
  have hg : Integrable g μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ k, g k ∂μ) = moments μ a b := by
    funext i
    rw [moments_apply]
    exact ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).integral_comp_comm hg).symm
  rw [← he, ← L.integral_comp_comm hg]
  simp only [g, map_smul, smul_eq_mul]

variable [T2Space P] [μ.InnerRegularCompactLTTop]

/-- On finitely many continuous functions, evaluation at one is realized by a
single weight of finite translation span against the given Haar measure. -/
theorem interpolate_one : ∃ b ∈ finiteWeights, ∀ i, (∫ k, b k * a i k ∂μ) = a i 1 := by
  let y : ι → ℂ := fun i => a i 1
  suffices y ∈ LinearMap.range (moments μ a) by
    obtain ⟨b,hb⟩ := this
    exact ⟨b.val,b.property,fun i => (moments_apply μ a b i).symm.trans (congrFun hb i)⟩
  by_contra hn
  obtain ⟨l,hl,hle⟩ := Submodule.exists_le_ker_of_notMem hn
  let L := l.toContinuousLinearMap
  let g : C(P, ℂ) := ⟨fun k => L (fun i => a i k),
    L.continuous.comp (continuous_pi fun i => (a i).continuous)⟩
  have hg : g = 0 := by
    apply eq_of_finiteWeights μ
    intro b hb
    have hzero : L (moments μ a ⟨b,hb⟩) = 0 := hle (LinearMap.mem_range_self _ _)
    exact (moments_integral μ a ⟨b,hb⟩ L).trans (hzero.trans (by simp))
  exact hl (DFunLike.congr_fun hg 1)

end Moments

attribute [local instance] partTopology domainTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact LeviInduction.domainMeasurable LeviInduction.domainBorel
  compactGroup secondGroup borelGroup

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    (K : ArchCompact Z S) {f : Z.Domain S → ℂ}

private theorem interpolate_component (hf : SmoothOnDomain Z S f) (s : Finset (Z.Domain S))
    (j : G.Indices S) : ∃ b : C(K.Pair j, ℂ), b ∈ finiteWeights ∧
      ∀ x : Z.domain S j, (⟨j,x⟩ : Z.Domain S) ∈ s →
        (∫ k : K.Pair j, b k * f ⟨j,k.1.val⁻¹ * x * k.2.val⟩ ∂haar) = f ⟨j,x⟩ := by
  let U := Sigma.mk j ⁻¹' (s : Set (Z.Domain S))
  have hU : U.Finite := s.finite_toSet.preimage sigma_mk_injective.injOn
  let := hU.fintype
  obtain ⟨b,hb,he⟩ := interpolate_one (haar : Measure (K.Pair j)) (fun x : U => K.orbit hf x.val)
  refine ⟨b,hb,fun x hx => ?_⟩
  exact (he ⟨x,hx⟩).trans (by simp [orbit])

theorem interpolate (ha : ∀ w, Sum.inl w ∈ S) (hz : ∀ j z, Z.embedAt S j z ∈ Z.domain S j)
    (hc : ∀ j (x : Z.domain S j) z,
      f ⟨j,(⟨Z.embedAt S j z,hz j z⟩ : Z.domain S j) * x⟩ = (ζ.onPlaces S z : ℂ)⁻¹ * f ⟨j,x⟩)
    (hf : SmoothOnDomain Z S f) (hk : CompactSupportMod Z S f) (s : Finset (Z.Domain S)) :
    ∃ g ∈ (hecke ζ S ha hz K).space, ∀ x ∈ s, g x = f x := by
  choose b hb he using K.interpolate_component hf s
  refine ⟨K.average b f,K.average_mem b ha hz hb hc hf hk,?_⟩
  rintro ⟨j,x⟩ hx
  exact he j x hx

theorem approximatesSmooth (ζ : Z.Character) (ha : ∀ w, Sum.inl w ∈ S)
    (hz : ∀ j z, Z.embedAt S j z ∈ Z.domain S j) : (hecke ζ S ha hz K).ApproximatesSmooth := by
  intro f hc hf hk
  choose g hg he using K.interpolate (ζ := ζ) ha hz hc hf hk
  have ht : Tendsto g atTop (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({x} : Finset (Z.Domain S))] with s hs
    exact (he s x (hs (Finset.mem_singleton_self _))).symm
  exact mem_closure_of_tendsto ht (Eventually.of_forall hg)

end GeometricTests.ArchCompact

namespace CoefficientSystem.Resolved

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved} {A : CoefficientCase.{u,v,w,r} F}

theorem HeckeRealization.approximatesSmooth (M : X.HeckeRealization) (ha : A ∈ X.cases) :
    A.T.ApproximatesSmooth := by
  have h : (M.H ha).toCase.T.ApproximatesSmooth :=
    (M.H ha).K.approximatesSmooth (M.H ha).ζ (M.H ha).arch (M.H ha).center
  rw [M.eq ha] at h
  exact h

end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
