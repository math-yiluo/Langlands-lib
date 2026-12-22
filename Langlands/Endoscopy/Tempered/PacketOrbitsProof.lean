import Langlands.Endoscopy.Tempered.PacketOrbitsStatement
import Langlands.Endoscopy.Tempered.ProjectedOrbitsProof
import Langlands.Analysis.Local.PeriodicQuotientAutomorphism

/-! # From pure packet values to all smooth tests in the ordered chart -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous TablePlace HarmonicAnalysis MeasureTheory Generic Generic.ClassicalPacket
open Langlands.Endoscopy.Classification

universe u v w i g r o a x c G V f h j b t z l

private def onIdentity (L : LocalGroup.{g}) (f : SchwartzBruhat L.X) :
    {s : SchwartzBruhat L.X // ∀ x, x ∉ L.identity → s x = 0} :=
  ⟨SchwartzBruhat.extendZero (U := (L.identity : Set L.X)) L.identity.isOpen
    (SchwartzBruhat.restrictClosed (Z := (L.identity : Set L.X)) L.identity.isClosed f),
    fun _ h => SchwartzBruhat.extendZero_apply_of_not_mem _ _ h⟩

private theorem onIdentity_apply (L : LocalGroup.{g}) (f : SchwartzBruhat L.X)
    (x : L.X) (hx : x ∈ L.identity) : (onIdentity L f).val x = f x := by
  unfold onIdentity
  rw [SchwartzBruhat.extendZero_apply_of_mem _ _ hx]
  rfl

private theorem full_packet_value (P : TablePlace.{u,v,w,i,g,r,o,a})
    {U : Type G} [Group U] [TopologicalSpace U] (δ : U ≃ₜ* P.orderedPair)
    (L : Distribution U)
    (hp : ∀ p, L (pairRestriction P.positiveGroup P.negativeGroup δ (P.productTest p)) = P.pair.value p)
    (t : SchwartzBruhat U) : L t = P.productForm (pairExtension P.positiveGroup P.negativeGroup δ t) := by
  obtain ⟨n,x,y,h⟩ := SchwartzBruhat.exists_tensor_expansion
    (pairExtension P.positiveGroup P.negativeGroup δ t)
  let p (i : Fin n) : P.pair.Tests :=
    (onIdentity P.positiveGroup (x i), onIdentity P.negativeGroup (y i))
  have ht : t = ∑ i, pairRestriction P.positiveGroup P.negativeGroup δ (P.productTest (p i)) := by
    ext q
    rw [Submodule.coe_sum, Finset.sum_apply]
    have hq := h (δ q).val.1 (δ q).val.2
    unfold pairExtension at hq
    rw [LinearMap.comp_apply] at hq
    erw [SchwartzBruhat.extendZero_apply_of_mem
      (U := (P.orderedPair : Set (P.positiveGroup.X × P.negativeGroup.X))) _ _ (δ q).property] at hq
    change t (δ.symm (δ q)) = _ at hq
    rw [δ.symm_apply_apply] at hq
    refine hq.trans (Finset.sum_congr rfl fun i _ => ?_)
    change _ = (onIdentity P.positiveGroup (x i)).val (δ q).val.1 *
      (onIdentity P.negativeGroup (y i)).val (δ q).val.2
    rw [onIdentity_apply _ _ _ (δ q).property.1, onIdentity_apply _ _ _ (δ q).property.2]
  rw [ht, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp, pairExtension_restriction _ _ δ _ (P.productTest_support (p i)), P.productForm_test]

private theorem preserve_symm {U : Type t} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [LocallyCompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (μ : Measure U) [μ.IsHaarMeasure] [μ.Regular] (a : U ≃ₜ* U) (ha : Function.Involutive a) :
    Measure.map a.symm μ = μ := by
  have hs : a.symm = a := by
    ext y
    exact a.injective ((a.apply_symm_apply y).trans (ha y).symm)
  rw [hs]
  exact (QuotientIntegration.measurePreserving_of_iterate a (m := 2) (by decide)
    (fun x => ha x) μ).map_eq

theorem packetOrbits : PacketOrbitsStatement.{u,v,w,i,g,r,o,a,x,c,G,V,f,h,j,b,t,z,l} := by
  intro P _ _ hi hc F₁ _ _ _ _ _ X₁ X₂ V₁ V₂ β X N F D k rows matchTest hmatch
  obtain ⟨e, δ, he, hocc, hd, ho, hf, hp, ⟨L,hL,hpL⟩, A, B, src, tgt, hraw, hmove,
    a₁, a₂, ha, h₁, h₂⟩ := rows
  have ha' (a : P.H ≃ₜ* P.H) (h : a = P.c ∨ a = .refl _) : Measure.map a.symm P.haar = P.haar := by
    rcases h with rfl | rfl
    · exact hc
    · exact Measure.map_id
  have hm₁ : Measure.map a₁.symm P.haar = P.haar := ha' a₁ (ha.imp And.left And.left)
  have hm₂ : Measure.map a₂.symm P.haar = P.haar := ha' a₂ (ha.elim And.right (fun h => .inl h.2))
  refine projectedOrbits P D k (X₁.μ.prod X₂.μ) β V₁.c V₂.c matchTest e δ he hocc hd hi hc ho hf hp
    (fun t => (hL t).trans (full_packet_value P δ L hpL t)) A B
    (fun γ => Classical.choice (src γ)) (fun γ => Classical.choice (tgt γ)) ?_ hmove
    (fun f s h => hraw f s (hmatch f s h)) a₁ a₂ ha ⟨hm₁, ?_, h₁⟩ ⟨hm₂, ?_, h₂⟩
  · intro f p h γ
    let s := pairRestriction P.positiveGroup P.negativeGroup β (P.productTest p)
    have hm : P.chartMatches β f s := by
      unfold chartMatches s
      rw [pairExtension_restriction _ _ β _ (P.productTest_support p)]
      exact h
    exact hraw f s hm γ
  · apply preserve_symm
    intro y
    exact Prod.ext (V₁.involutive y.1) rfl
  · apply preserve_symm
    intro y
    exact Prod.ext rfl (V₂.involutive y.2)

end Langlands.Endoscopy.Tempered
