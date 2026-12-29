import Langlands.Endoscopy.Tempered.CriticalExclusionStatement

/-! # Vanishing of the inducing and proper terms off the image of transfer -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Tempered
open Langlands.Stabilization
open Langlands.Stabilization.Global HeckeSpectrum Spectral
open Filter Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Spectral.AdelicTwist.Stability

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.StandardModel SiteDetection HeckeDiagram WeakGlobalization
universe B r₁ u₁ v₁ w₁ i w v
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

private theorem emptyProduct {F : Type} [Field F] [NumberField F] {E : Type}
    [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{B}} {n : ℕ}
    {X : HeckeStage F} {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
    {L : LocalData I W} {J : Type} {Ω : Type v} [AddCommGroup Ω]
    (χ : SiteParity.Data C J Ω) (A₀ : L.Simple C) (b : J) (Φ : HeckeParameter X E C n)
    (R : HeckeRanks F E C) (φ : LinearParameters C n) :
    SiteSources.Product χ A₀ b Φ R φ 0 := by
  refine ⟨Empty, Empty.elim, Empty.elim, fun _ => 0, ?_, fun k => k.elim⟩
  convert hasSum_fintype _ using 1
  · simp
  · infer_instance

private theorem offImage {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    {α β : Type} (q : α → β) (p : ↥(X.U.CA X.D) → α) (D : X.U.ClassParts X.D)
    {c : β} (hc : c ∉ Set.range q) (g : X.D.space) : X.component (q ∘ p) D c g = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨b, hb⟩ => hc ⟨p b, hb⟩)

theorem criticalExclusion : CriticalExclusionStatement.{B,r₁,u₁,v₁,w₁,i,w,v} := by
  intro F _ _ E _ _ _ C n X Φ Idx A D _ _ K ram I T S B P N d O Y Z R Q h φ M
    I₀ _ W _ _ L Ω _ χ A₀ j
  constructor
  · intro inactive
    refine ⟨?_, ?_, fun hm => (inactive (.inr (.inr hm))).elim⟩
    · intro V hv a ha k y hy
      exact (inactive (.inl ⟨V, hv, a, ha, k, y, hy⟩)).elim
    · intro e g hg
      have zero := fun {z : ℂ} (hz : z ≠ 0 → False) => Classical.byContradiction hz
      have eq := zero (fun hne => inactive (.inr (.inl ⟨e, g, hg, hne⟩)))
      rw [eq]
      exact emptyProduct χ A₀ j Φ R φ
  · intro excluded
    refine ⟨?_, fun hm => .inr (.inr hm)⟩
    rintro (⟨V, hv, a, ha, _⟩ | ⟨e, g, _, hne⟩ | hm)
    · exact (excluded.outside ⟨_, ha.2⟩).elim
    · exact (hne (offImage _ _ _ excluded.outside g)).elim
    · exact hm

end Langlands.Endoscopy.Tempered
