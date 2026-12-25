import Langlands.Stabilization.Global.HeckeDictionary

/-! # The ordinary character dictionary on a projected test: proof

At a fixed radius the component character expansion is reindexed along the
injection of the dictionary, extended by zero to the terms of that size, and
regrouped by infinitesimal character. Summing over the nonnegative radii then
uses the radius decomposition of the semi-finite adelic trace.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global
open Spectral HeckeRegroup

universe r v w

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

/-- Identify the two invariant traces on each radius and sum the result. -/
theorem heckeDictionary : HeckeDictionaryStatement.{r,v,w} := by
  unfold HeckeDictionaryStatement
  intro hC hR hU hL F _ _ Y X _ _ D K ram I C S N a f φ
  have shell : ∀ t, C.Dictionary S N a t f φ →
      HasSum (fun ν : Shell N t => S.traceAt a ν.val φ) (C.invariant t f) := by
    intro t d
    have h1 := (((hC C f).2.2.1 t).1 d.lift d.project d.estimated).2
    let g : I → ℂ := fun i => a i * (S.rep i).character φ
    let s : Set I := {i | N.imaginarySize (S.infinitesimal i) = t}
    have h2 : HasSum (s.indicator g ∘ d.index) (C.invariant t f) := by
      convert h1 using 1
      funext π
      rw [Function.comp_apply, Set.indicator_of_mem (show d.index π ∈ s from d.size π)]
      simp only [g, d.weight π, d.character π]
    have h3 : HasSum (s.indicator g) (C.invariant t f) := by
      refine (d.index.injective.hasSum_iff fun i hi => ?_).1 h2
      by_cases hs : i ∈ s
      · rw [Set.indicator_of_mem hs]
        rcases d.outside i hs hi with h | h
        · simp only [g, h, zero_mul]
        · simp only [g, h, mul_zero]
      · exact Set.indicator_of_notMem hs _
    have h4 := h3.tsum_fiberwise S.infinitesimal
    have h5 : ∀ ν, ν ∉ Set.range (Subtype.val : Shell N t → _) →
        ∑' i : S.infinitesimal ⁻¹' {ν}, s.indicator g i = 0 := by
      intro ν hν
      have h0 : ∀ i : S.infinitesimal ⁻¹' {ν}, s.indicator g i = 0 := by
        intro i
        refine Set.indicator_of_notMem (fun hi => hν ⟨⟨ν, ?_⟩, rfl⟩) _
        have hi' : S.infinitesimal i.val = ν := i.prop
        rw [← hi']
        exact hi
      rw [tsum_congr h0, tsum_zero]
    have h6 := (Subtype.val_injective.hasSum_iff h5).2 h4
    convert h6 using 1
    funext ν
    rw [Function.comp_apply, tsum_subtype, AdelicSpectrum.traceAt]
    refine tsum_congr fun i => ?_
    rw [AdelicSpectrum.infinitesimalPart]
    by_cases h : S.infinitesimal i = ν.val
    · have hi : i ∈ s := show N.imaginarySize (S.infinitesimal i) = t by
        rw [h]
        exact ν.prop
      rw [Set.indicator_of_mem (show i ∈ S.infinitesimal ⁻¹' {ν.val} from h),
        Set.indicator_of_mem hi,
        Set.indicator_of_mem (show i ∈ {i | S.infinitesimal i = ν.val} from h)]
    · rw [Set.indicator_of_notMem (show i ∉ S.infinitesimal ⁻¹' {ν.val} from h),
        Set.indicator_of_notMem (show i ∉ {i | S.infinitesimal i = ν.val} from h), zero_mul]
  refine ⟨fun t d => ⟨shell t d, (shell t d).tsum_eq.symm⟩, fun hs hd => ?_⟩
  convert (hR hU hL S N a hs φ).2.1 using 1
  funext t
  obtain ⟨d⟩ := hd t.val t.prop
  exact (shell t.val d).tsum_eq.symm

end Langlands.Stabilization.Global
