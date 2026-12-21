import Langlands.Endoscopy.CoTempered.CompactIntegral
import Langlands.Endoscopy.CoTempered.CompactCoefficientsProof
import Langlands.Endoscopy.CoTempered.ChamberNormalizationProof

/-! # Convergent models in the compact diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology MeasureTheory GenericIntertwining

universe u g r m n

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N}
  {R : Reflection O} [MeasurableSpace R.maximalDomain] [MeasurableSpace R.refinedDomain]
  {ν : Measure R.maximalDomain} {ν₀ : Measure R.refinedDomain}

private theorem transport {F : Fiber.{g,r} G} {B : F.Bottom} {a b : ℂ}
    (C : ChamberModels.{g,r,m,n} R ν ν₀ B a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    Nonempty ((Raw.unscale B a b).Convergent.{g,r,m,n} R ν ν₀) := by
  refine ⟨⟨C.π, C.σ, C.i, C.source, C.target, C.source₀, C.target₀,
    C.include_left, C.include_right, ?_, ?_⟩⟩
  · obtain ⟨J, hJ, he⟩ := C.maximal
    suffices C.target.toIntertwiningMap.comp
        ((Raw.unscale B a b).J.comp C.source.symm.toIntertwiningMap) = J by
      rw [this]
      exact hJ
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
    change C.target (a⁻¹ • F.maximal (C.source.symm f)) = J f
    rw [map_smul, he, inv_smul_smul₀ ha, Representation.Equiv.apply_symm_apply]
  · obtain ⟨J₀, hJ₀, he⟩ := C.refined
    suffices C.target₀.toIntertwiningMap.comp
        ((Raw.unscale B a b).J₀.comp C.source₀.symm.toIntertwiningMap) = J₀ by
      rw [this]
      exact hJ₀
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
    change C.target₀ (b⁻¹ • B (C.source₀.symm f)) = J₀ f
    rw [map_smul, he, inv_smul_smul₀ hb, Representation.Equiv.apply_symm_apply]
end

/-- The compact and chamber data give the common raw family used in the diagram. -/
theorem compactIntegral : CompactIntegralStatement.{u,g,r,m,n} := by
  intro G _ _ _ _ K D B X μ d T I a b J hm hb P L N O R closed _ _ _ _ _ _ μN _ ν ν₀
    lift same maximal refined A ho hn hA
  have h := (chamberNormalization X μ T I).2.2 D.charts B
  have hc (z : ℂ) (hz : z ∈ A) :
      ∀ᶠ s in 𝓝[≠] z, Nonempty ((J s).Convergent.{g,r,m,n} R ν ν₀) := by
    filter_upwards [h.2 z, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)] with s hs hsA
    exact transport (hA s hsA).some hs.1 hs.2.1
  obtain ⟨z, hz⟩ := hn
  exact ⟨hc, ⟨{
    closed, μ := μN, ν, ν₀, lift, same, maximal, refined, raw := J,
    chamber := ⟨z, hc z hz⟩,
    regular := h.1 (compactCoefficients.{g,r,0}.2 D B hm hb),
    scales := (h.2 0).mono fun _ hs => hs.2.2.1 }⟩⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
