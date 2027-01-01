import Langlands.Endoscopy.SimultaneousTransfer.CompactLifting
import Langlands.Endoscopy.SimultaneousTransfer.BoundedFamilies

/-! # Closed support for singular matching and its simultaneous consequence -/
noncomputable section
universe u w
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis StableRepresentatives
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y)

/-- Rational source points occurring in limiting pairs with non-strong target. -/
def singularSources : Set (rationalPoints X.G) := Prod.fst '' A.singularPairs

variable [CharZero F]

theorem singularSources_irregular {p : rationalPoints X.G} (hp : p ∈ A.singularSources) :
    ¬ Nonempty (RegularModel X.α p) := by
  obtain ⟨z, hz, rfl⟩ := hp
  exact A.irregular_of_singular hz

theorem singularSources_conj {p : rationalPoints X.G} (hp : p ∈ A.singularSources)
    (g : rationalPoints X.G) : (rationalTwist X.α).conj g p ∈ A.singularSources := by
  let f := fun z : rationalPoints X.G × rationalPoints Y.H => ((rationalTwist X.α).conj g z.1, z.2)
  have hf : Continuous f := by
    have hc : Continuous (fun z : rationalPoints X.G × rationalPoints Y.H =>
        g⁻¹ * z.1 * (rationalPoints.mapEquiv X.α g)) :=
      (continuous_const.mul continuous_fst).mul continuous_const
    exact hc.prodMk continuous_snd
  have hm : Set.MapsTo f A.regularPairs A.regularPairs := by
    intro z hz
    have hr := NormData.Related.source_of_conj hz.2 (TwistedSpace.conj_inv_conj _ g z.1)
    exact ⟨A.N.model_of_strong_related (A.N.strong_of_related (p := ⟨z.1, hz.1⟩) hz.2) hr, hr⟩
  obtain ⟨z, hz, rfl⟩ := hp
  exact ⟨f z, ⟨hm.closure hf hz.1, hz.2⟩, rfl⟩

/-- A single compact regular source set bounds all regular matches near a
point exactly when the point is outside the singular source projection. -/
theorem notMem_singularSources_iff (p : rationalPoints X.G) :
    p ∉ A.singularSources ↔ ∃ S : Set (rationalPoints X.G), IsCompact S ∧
      (∀ q ∈ S, Nonempty (RegularModel X.α q)) ∧
      ∀ᶠ q in 𝓝 p, ∀ y, (q, y) ∈ A.regularPairs → y ∈ A.N.normRegion S := by
  constructor
  · intro hp
    obtain ⟨C, hc, hcp⟩ := exists_compact_mem_nhds p
    obtain ⟨K, hk, hb⟩ := A.boundedNorm C hc
    let B := K ∩ (fun y => (p, y)) ⁻¹' closure A.regularPairs
    have hB : IsCompact B := hk.inter_right
      (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
    have hm : B ⊆ A.matchedLocus := by
      have h : Set.MapsTo Prod.snd A.regularPairs A.matchedLocus :=
        fun z hz => ⟨⟨z.1, hz.1⟩, hz.2⟩
      intro y hy
      apply A.matched_of_mem_closure (h.closure continuous_snd hy.2)
      exact of_not_not fun hn => hp ⟨(p, y), ⟨hy.2, hn⟩, rfl⟩
    obtain ⟨S, hs, hr, hS⟩ := A.compact_lifting hB hm
    have hdis : {p} ×ˢ (K ∩ (interior (A.N.normRegion S))ᶜ) ⊆ (closure A.regularPairs)ᶜ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hz
      change x = p at hx
      subst x
      exact hy.2 (hS ⟨hy.1, hz⟩)
    obtain ⟨U, V, hu, _, hpu, hv, he⟩ := generalized_tube_lemma isCompact_singleton
      (hk.inter_right isOpen_interior.isClosed_compl) isClosed_closure.isOpen_compl hdis
    refine ⟨S, hs, hr, ?_⟩
    filter_upwards [hu.mem_nhds (hpu rfl), hcp] with q hq hq'
    intro y hy
    have hstrong := A.N.strong_of_related (p := ⟨q, hy.1⟩) hy.2
    obtain ⟨w, hw, hgw⟩ := hb q hq' y hstrong hy.2
    apply A.normRegion_geometric _ (geometricConjugate.symm hgw)
    apply interior_subset
    by_contra hn
    apply he (Set.mk_mem_prod hq (hv ⟨hw, hn⟩))
    have hreg : w ∈ A.N.normRegion {q} := A.normRegion_geometric ⟨q, rfl, hy.2⟩ hgw
    obtain ⟨r, hrq, he'⟩ := hreg
    change r = q at hrq
    exact subset_closure ⟨hy.1, hrq ▸ he'⟩
  · rintro ⟨S, hs, hr, h⟩ ⟨z, hz, rfl⟩
    apply hz.2
    apply A.closure_normRegion hs hr
    apply mem_closure_iff_frequently.mpr
    intro hn
    apply mem_closure_iff_frequently.mp hz.1
    filter_upwards [continuousAt_fst.eventually h, continuousAt_snd.eventually hn] with w hw hw'
    exact fun hw'' => hw' (hw w.2 hw'')

theorem isClosed_singularSources : IsClosed A.singularSources := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨S, hc, hr, h⟩ := (A.notMem_singularSources_iff p).mp hp
  filter_upwards [eventually_eventually_nhds.mpr h] with q hq
  exact (A.notMem_singularSources_iff q).mpr ⟨S, hc, hr, hq⟩

end LocalMatching

namespace LocalFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)

theorem bounded_of_vanish (f : SchwartzBruhat (rationalPoints Z.X.G))
    (hf : ∀ e, ∀ p ∈ (Z.main e).singularSources, f p = 0) :
    Z.X.tests.classOf f ∈ Z.boundedClasses :=
  (Submodule.mem_iInf _).mpr fun e => (Z.main e).bounded_of_vanish f
    (fun z hz => hf e _ ⟨z, hz, rfl⟩)

/-- Vanishing is needed only on singular source projections at the elliptic occurrences. -/
theorem full_auxiliary_of_vanish (R : RowLaws.{u}) (C : Z.Compatible)
    (var : ∀ e, (Z.main e).SliceVariation) (f : SchwartzBruhat (rationalPoints Z.X.G))
    (hf : ∀ e, ∀ p ∈ (Z.main e).singularSources, f p = 0) :
    ∃ g : Z.AuxiliaryTests, Z.compatibleTests g ∧ Z.matchesTests f g ∧ Z.matchesProper f g ∧
      ∀ e y, (g (Z.top e)).val y ≠ 0 → (Z.Y (Z.top e)).E.project y ∈ (Z.main e).N.strongLocus :=
  ⟨_, Z.boundedTests_spec R C var f (Z.bounded_of_vanish f hf)⟩

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
