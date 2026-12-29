import Langlands.Endoscopy.SimultaneousTransfer.RegularCompact
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper

/-! # Joint properness of twisted orbits on a regular slice -/
noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology QuotientIntegration
open scoped PointInstances

namespace RegularSlice
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

variable {T : Type v} [TopologicalSpace T]

private theorem proper_fiberwise {Q : Type w} [TopologicalSpace Q]
    {Y : Type u} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (f : T × Q → Y) (hc : Continuous f)
    (bound : ∀ t : T, ∀ C : Set Y, IsCompact C →
      ∃ L : Set Q, IsCompact L ∧ ∀ᶠ s in 𝓝 t, ∀ q, f (s, q) ∈ C → q ∈ L) :
    IsProperMap (fun z => (z.1, f z)) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_fst.prodMk hc, ?_⟩
  rintro U ⟨t, y⟩ h
  have ht : Tendsto Prod.fst (U : Filter (T × Q)) (𝓝 t) :=
    (continuous_fst.tendsto (t, y)).comp h
  have hy : Tendsto f (U : Filter (T × Q)) (𝓝 y) := (continuous_snd.tendsto (t, y)).comp h
  obtain ⟨C, hc₁, hc₂⟩ := exists_compact_mem_nhds y
  obtain ⟨L, hl, he⟩ := bound t C hc₁
  have hL : L ∈ U.map Prod.snd := by
    change ∀ᶠ z in (U : Filter (T × Q)), z.2 ∈ L
    filter_upwards [ht.eventually he, hy hc₂] with z hz hz'
    exact hz z.2 hz'
  obtain ⟨q, _, hq⟩ := hl.ultrafilter_le_nhds' _ hL
  have hq' : Tendsto Prod.snd (U : Filter (T × Q)) (𝓝 q) := hq
  have hz : (U : Filter (T × Q)) ≤ 𝓝 (t, q) := tendsto_id'.mp (ht.prodMk_nhds hq')
  exact ⟨(t, q), Prod.ext rfl (tendsto_nhds_unique ((hc.tendsto _).mono_left hz) hy), hz⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {α : G ≅ G}

/-- A family of twisted orbit maps on a common left coset space, retaining the parameter. -/
def familyOrbit (p : T → Regular α) {H : Subgroup (rationalPoints G)}
    (sub : ∀ t, H ≤ (rationalTwist α).centralizer (p t).val)
    (z : T × LeftQuotient H) : T × rationalPoints G :=
  (z.1, cosetOrbit (rationalTwist α) (p z.1).val (sub z.1) z.2)

theorem continuous_familyOrbit (p : T → Regular α) {H : Subgroup (rationalPoints G)}
    (sub : ∀ t, H ≤ (rationalTwist α).centralizer (p t).val)
    (hp : Continuous (fun t => (p t).val)) : Continuous (familyOrbit p sub) := by
  apply (IsOpenQuotientMap.id.prodMap
    (leftQuotient_isOpenQuotientMap H)).isQuotientMap.continuous_iff.mpr
  have hα : Continuous (rationalPoints.map α.hom) := continuous_rationalPointMap F α.hom.hom.hom
  change Continuous (fun z : T × rationalPoints G =>
    (z.1, z.2⁻¹ * (p z.1).val * rationalPoints.map α.hom z.2))
  exact continuous_fst.prodMk ((continuous_snd.inv.mul (hp.comp continuous_fst)).mul
    (hα.comp continuous_snd))

/-- A compact bound on the central orbit gives a compact bound on the cosets. -/
private theorem compact_cosets [CharZero F] (D : Source α) (p : Regular α)
    {H : Subgroup (rationalPoints G)} (sub : neutralPoints (D.model p).i ≤ H)
    {C : Set (rationalPoints G)} (hc : IsCompact C) :
    ∃ L : Set (LeftQuotient H), IsCompact L ∧ ∀ x, (rationalTwist α).conj x p.val ∈ C →
      leftQuotientMap H x ∈ L := by
  have : IsAffineHom G.X.hom := D.reductive.isAffineHom
  let Z := neutralPoints (D.model p).i
  let π : LeftQuotient Z → LeftQuotient H := Quotient.map' id (by
    intro x y e
    exact QuotientGroup.rightRel_apply.mpr (sub (QuotientGroup.rightRel_apply.mp e)))
  have hπ : Continuous π := (leftQuotient_isOpenQuotientMap Z).isQuotientMap.continuous_iff.mpr
    (leftQuotient_isOpenQuotientMap H).continuous
  have ho := semisimpleOrbitProper G D.reductive α D.finiteOrder p.val
    (D.model p).toSemisimpleModel (D.le p)
  exact ⟨_, (ho.isCompact_preimage hc).image hπ, fun x hx => ⟨leftQuotientMap Z x, hx, rfl⟩⟩

theorem isProperMap_familyOrbit [CharZero F] (D : Source α) (p : T → Regular α)
    {H : Subgroup (rationalPoints G)} (sub : ∀ t, H ≤ (rationalTwist α).centralizer (p t).val)
    (le : ∀ t, neutralPoints (D.model (p t)).i ≤ H)
    (hp : Continuous (fun t => (p t).val))
    (slice : ∀ t, ∀ᶠ s in 𝓝 t, (p s).val * (p t).val⁻¹ ∈ H) :
    IsProperMap (familyOrbit p sub) := by
  apply proper_fiberwise (fun z => (familyOrbit p sub z).2) (continuous_familyOrbit p sub hp).snd
  intro t C hc
  obtain ⟨K, hk, hnear⟩ := compact_regular D.reductive D.finiteOrder (D.model (p t)) hc
  obtain ⟨L, hl, hb⟩ := compact_cosets D (p t) (le t) hk
  refine ⟨L, hl, ?_⟩
  filter_upwards [(hp.tendsto t).eventually hnear, slice t] with s hs hs'
  intro q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact fun hx => hb x (hs (sub t hs') x hx)

end RegularSlice
end Langlands.Endoscopy.SimultaneousTransfer
