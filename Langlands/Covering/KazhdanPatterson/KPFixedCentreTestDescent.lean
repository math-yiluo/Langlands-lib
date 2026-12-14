import Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedTest

/-! # Descent of restricted products of tests -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open Filter Topology
open scoped Classical RestrictedProduct
namespace Langlands.KazhdanPatterson

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {ω : ∀ i, Subgroup.center (G i) →* ℂˣ} {f : ∀ i, G i → ℂ}
  {H : Type*} [Group H] [TopologicalSpace H]
local notation "R" => Πʳ i, [G i, K i]

/-- A quotient on which central elements lift to central tuples and the
central character has the specified restrictions to single places. -/
structure IsKPTestQuotient (p : (Πʳ i, [G i, K i]) →* H) (Ω : Subgroup.center H →* ℂˣ)
    (ω : ∀ i, Subgroup.center (G i) →* ℂˣ) : Prop where
  quotient : IsQuotientMap p
  central : ∀ z, p z ∈ Subgroup.center H → ∀ i, z i ∈ Subgroup.center (G i)
  continuous : Continuous Ω
  single : ∀ i (z : Subgroup.center (G i)) (hz : p (RestrictedProduct.mulSingle K i z.val) ∈
    Subgroup.center H), Ω ⟨_, hz⟩ = ω i z

namespace IsKPTestQuotient

variable {p : (Πʳ i, [G i, K i]) →* H} {Ω : Subgroup.center H →* ℂˣ}
  (hp : IsKPTestQuotient p Ω ω)

include hp in
theorem central_image (z : R) (hz : ∀ i, z i ∈ Subgroup.center (G i)) :
    p z ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff]
  intro x
  obtain ⟨y, rfl⟩ := hp.quotient.surjective x
  rw [← map_mul, ← map_mul]
  congr 1
  ext i
  exact Subgroup.mem_center_iff.mp (hz i) (y i)

private def trunc (z : R) (S : Finset ι) : R :=
  ⟨fun i => if i ∈ S then z i else 1, z.eventually.mono fun i hi => by
    change (if i ∈ S then z i else 1) ∈ K i
    split
    · exact hi
    · exact (K i).one_mem⟩

private theorem trunc_tendsto (z : R) : Tendsto (trunc z) atTop (𝓝 z) := by
  let S := {i | z i ∈ K i}
  have hs : cofinite ≤ principal S := le_principal_iff.mpr z.eventually
  let z' : Πʳ i, [G i, K i]_[principal S] := ⟨z, fun _ hi => hi⟩
  let t : Finset ι → Πʳ i, [G i, K i]_[principal S] := fun T =>
    ⟨trunc z T, fun i hi => by
      change (if i ∈ T then z i else 1) ∈ K i
      split
      · exact hi
      · exact (K i).one_mem⟩
  have ht : Tendsto t atTop (𝓝 z') := by
    apply RestrictedProduct.isEmbedding_coe_of_principal.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with T hT
    exact (ite_eq_left (hT (Finset.mem_singleton_self i))).symm
  exact ((RestrictedProduct.continuous_inclusion hs).continuousAt (x := z')).tendsto.comp ht

include hp in
private theorem character (z : R) (hz : ∀ i, z i ∈ Subgroup.center (G i)) :
    Tendsto (fun S : Finset ι => ∏ i ∈ S, ω i ⟨z i, hz i⟩) atTop
      (𝓝 (Ω ⟨p z, hp.central_image z hz⟩)) := by
  have ht (S : Finset ι) : p (trunc z S) ∈ Subgroup.center H := by
    apply hp.central_image
    intro i
    change (if i ∈ S then z i else 1) ∈ Subgroup.center (G i)
    split
    · exact hz i
    · exact Subgroup.one_mem _
  have he (S : Finset ι) : Ω ⟨_, ht S⟩ = ∏ i ∈ S, ω i ⟨z i, hz i⟩ := by
    induction S using Finset.induction_on with
    | empty =>
      have h1 : trunc z ∅ = 1 := by ext i; simp [trunc]
      rw [show (⟨_, ht ∅⟩ : Subgroup.center H) = 1 from Subtype.ext (by simp [h1]), map_one,
        Finset.prod_empty]
    | @insert i T hi ih =>
      have hm : p (RestrictedProduct.mulSingle K i (z i)) ∈ Subgroup.center H := by
        apply hp.central_image
        intro j
        by_cases hj : j = i
        · subst j; simpa using hz i
        · simp [Pi.mulSingle_eq_of_ne hj]
      have hmul : trunc z (insert i T) = RestrictedProduct.mulSingle K i (z i) * trunc z T := by
        ext j
        change _ = Pi.mulSingle i (z i) j * trunc z T j
        by_cases hj : j = i
        · subst j; simp [trunc, hi]
        · simp [trunc, hj]
      have e : (⟨_, ht (insert i T)⟩ : Subgroup.center H) = ⟨_, hm⟩ * (⟨_, ht T⟩ : Subgroup.center H) :=
        Subtype.ext (by change p _ = p _ * p _; rw [hmul, map_mul])
      rw [e, map_mul, hp.single i ⟨z i, hz i⟩ hm, ih, Finset.prod_insert hi]
  simp_rw [← he]
  apply hp.continuous.continuousAt.tendsto.comp
  exact tendsto_subtype_rng.mpr (hp.quotient.continuous.continuousAt.tendsto.comp (trunc_tendsto z))

include hp in
theorem equivariant (h : IsKPRestrictedTest K ω f) (z : R) (hz : p z ∈ Subgroup.center H) (g : R) :
    kpRestrictedTest K f (z * g) = (Ω ⟨p z, hz⟩ : ℂ)⁻¹ * kpRestrictedTest K f g := by
  have hz' := hp.central z hz
  have ht := hp.character z hz'
  have he : Tendsto (fun S : Finset ι => ∏ i ∈ S, (ω i ⟨z i, hz' i⟩ : ℂ)) atTop
      (𝓝 (Ω ⟨p z, hz⟩ : ℂ)) := by
    simpa only [Function.comp_def, Units.coe_prod] using
      (Units.continuous_val.continuousAt.tendsto.comp ht)
  refine tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter (Finset ι)))) ?_
  apply ((he.inv₀ (Ω ⟨p z, hz⟩).ne_zero).mul_const (kpRestrictedTest K f g)).congr'
  have hm := eventually_cofinite.mp (z * g).eventually
  have hg := eventually_cofinite.mp g.eventually
  filter_upwards [h.product, eventually_ge_atTop hm.toFinset, eventually_ge_atTop hg.toFinset]
    with S hS hmS hgS
  rw [hS (z * g) (fun i hi => of_not_not fun hn => hi (hmS (hm.mem_toFinset.mpr hn))),
    hS g (fun i hi => of_not_not fun hn => hi (hgS (hg.mem_toFinset.mpr hn))),
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => ((h.full i).2.1 ⟨z i, hz' i⟩ (g i)).symm

include hp in
/-- The restricted test descends to a full test with the given character. -/
theorem descend (h : IsKPRestrictedTest K ω f) :
    ∃ F : H → ℂ, IsKPFullTest Ω F ∧ ∀ g, F (p g) = kpRestrictedTest K f g := by
  choose s hs using hp.quotient.surjective
  let F := kpRestrictedTest K f ∘ s
  have he (g : R) : F (p g) = kpRestrictedTest K f g := by
    have hz : p (s (p g) * g⁻¹) = 1 := by rw [map_mul, map_inv, hs, mul_inv_cancel]
    have ht := hp.equivariant h _ (show p (s (p g) * g⁻¹) ∈ Subgroup.center H by rw [hz]; simp) g
    rw [inv_mul_cancel_right, show (⟨p (s (p g) * g⁻¹), _⟩ : Subgroup.center H) = 1 from
      Subtype.ext hz, map_one, Units.val_one, inv_one, one_mul] at ht
    exact ht
  refine ⟨F, ⟨hp.quotient.continuous_iff.mpr ?_, ?_, ?_⟩, he⟩
  · exact h.continuous.congr fun x => (he x).symm
  · intro z g
    obtain ⟨x, hx⟩ := hp.quotient.surjective z.val
    obtain ⟨y, rfl⟩ := hp.quotient.surjective g
    have hz : p x ∈ Subgroup.center H := hx.symm ▸ z.property
    rw [← hx, ← map_mul, he, he, hp.equivariant h x hz,
      show (⟨p x, hz⟩ : Subgroup.center H) = z from Subtype.ext hx]
  · obtain ⟨C, hC, hc⟩ := h.compact
    refine ⟨p '' C, hC.image hp.quotient.continuous, ?_⟩
    intro g hg
    obtain ⟨x, rfl⟩ := hp.quotient.surjective g
    rw [he] at hg
    obtain ⟨z, hz, y, hy, rfl⟩ := hc x hg
    exact ⟨⟨p z, hp.central_image z hz⟩, p y, ⟨y, hy, rfl⟩, map_mul p _ _⟩

end IsKPTestQuotient
end Langlands.KazhdanPatterson
