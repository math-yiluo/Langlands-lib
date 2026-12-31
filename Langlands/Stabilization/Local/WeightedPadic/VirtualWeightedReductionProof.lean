import Langlands.Stabilization.Local.WeightedPadic.WeightedInsertion

/-! # The trace span and the uniform level bound -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

/-- On the common compact subgroup the induced intertwiner acts on the values. -/
theorem sectionMap_compact {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {τ σ : TemperedOmega.{u} M} {s t : RealTorus Λ}
    {R : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s}
    {S : ∀ t, sections L e σ 0 ≃ₗ[ℂ] sections L e σ t}
    (hR : SameRestriction L e τ R) (hS : SameRestriction L e σ S)
    (f : (τ.atParameter e s).IntertwiningMap (σ.atParameter e t))
    (v : sections L e τ 0) (k : rationalPoints X.G) (hk : k ∈ L.L.chart.K) :
    (sectionMap L e (R s) (S t) f v).val k = f (v.val k) := by
  rw [← hS t _ k hk, sectionMap_eval, hR s _ k hk]

/-- The passage from weight compatibility to arbitrary linear combinations
of twisted traces, and the bound at a fixed ambient level. -/
theorem virtualWeightedReduction : VirtualWeightedReductionStatement.{u,v,r} := by
  intro F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C _ _ _ J hJ
  refine ⟨fun hnat => weighted_extension_of_naturality e C J hJ ?_, weighted_level e C J hJ⟩
  intro τ σ R₀ S W W' hr hs hw hw' s t f v
  apply sub_eq_zero.mp
  apply section_eq_zero_of_compact C.baseChart e
  intro k hk
  have h := hnat τ σ W W' hw hw' s t f v _ (sectionMap_compact hs hr f v) k hk
  exact sub_eq_zero.mpr (h.trans (sectionMap_compact hs hr f (W' t v) k hk).symm)

end Langlands.Stabilization.Local.WeightedPadic
