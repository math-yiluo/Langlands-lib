import Langlands.Covering.KazhdanPatterson.KPFixedCentreRealization

/-! # Products of tests with prescribed central character -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open Filter
open scoped Classical RestrictedProduct

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {ω : ∀ i, Subgroup.center (G i) →* ℂˣ} {f : ∀ i, G i → ℂ}
local notation "R" => Πʳ i, [G i, K i]

/-- Local tests compact modulo centre, spherical off a finite set. Only
values on the level and support in its central translates are prescribed there. -/
structure IsKPRestrictedTest (K : ∀ i, Subgroup (G i))
    (ω : ∀ i, Subgroup.center (G i) →* ℂˣ) (f : ∀ i, G i → ℂ) : Prop where
  full : ∀ i, IsKPFullTest (ω i) (f i)
  level : ∀ᶠ i in cofinite, IsCompact (K i : Set (G i)) ∧ (∀ x ∈ K i, f i x = 1) ∧
    ∀ x, f i x ≠ 0 → ∃ z : Subgroup.center (G i), ∃ y ∈ K i, x = z.val * y

/-- Product of local values on a restricted tuple. -/
def kpRestrictedTest (K : ∀ i, Subgroup (G i)) (f : ∀ i, G i → ℂ)
    (g : Πʳ i, [G i, K i]) : ℂ := ∏ᶠ i, f i (g i)

namespace IsKPRestrictedTest

variable (h : IsKPRestrictedTest K ω f)
include h

theorem product : ∀ᶠ S : Finset ι in atTop, ∀ g : R, (∀ i ∉ S, g i ∈ K i) →
    kpRestrictedTest K f g = ∏ i ∈ S, f i (g i) := by
  have ht := eventually_cofinite.mp h.level
  filter_upwards [eventually_ge_atTop ht.toFinset] with S hS g hg
  apply finprod_eq_prod_of_mulSupport_subset
  intro i hi
  by_contra hn
  have hp := of_not_not fun hno => hn (hS (ht.mem_toFinset.mpr hno))
  exact hi (hp.2.1 _ (hg i hn))

theorem continuous : Continuous (kpRestrictedTest K f) := by
  apply RestrictedProduct.continuous_dom.mpr
  intro S hS
  have ht : Sᶜ.Finite := le_principal_iff.mp hS
  obtain ⟨T, hT, hs⟩ := (h.product.and (eventually_ge_atTop ht.toFinset)).exists
  refine (continuous_finsetProd T (fun i _ => (h.full i).1.comp
    (RestrictedProduct.continuous_eval i))).congr ?_
  intro x
  exact (hT (RestrictedProduct.inclusion _ _ hS x) (fun i hi => x.2 (of_not_not fun hn => hi (hs (ht.mem_toFinset.mpr hn))))).symm

/-- A single compact set bounds the support up to multiplication by a
restricted tuple of central elements. -/
theorem compact : ∃ C : Set R, IsCompact C ∧ ∀ g : R, kpRestrictedTest K f g ≠ 0 →
    ∃ z : R, (∀ i, z i ∈ Subgroup.center (G i)) ∧ ∃ x ∈ C, g = z * x := by
  have hc : ∀ i, ∃ B : Set (G i), IsCompact B ∧
      (∀ x, f i x ≠ 0 → ∃ z : Subgroup.center (G i), ∃ y ∈ B, x = z.val * y) ∧
      ((IsCompact (K i : Set (G i)) ∧ ∀ x, f i x ≠ 0 →
        ∃ z : Subgroup.center (G i), ∃ y ∈ K i, x = z.val * y) → B = K i) := by
    intro i
    by_cases hp : IsCompact (K i : Set (G i)) ∧ ∀ x, f i x ≠ 0 →
        ∃ z : Subgroup.center (G i), ∃ y ∈ K i, x = z.val * y
    · exact ⟨_, hp.1, hp.2, fun _ => rfl⟩
    obtain ⟨B, hb, hs⟩ := (h.full i).2.2
    exact ⟨B, hb, hs, fun h' => (hp h').elim⟩
  choose B hB hs he using hc
  let S := {i | B i = (K i : Set (G i))}
  have hS : cofinite ≤ principal S := by
    rw [le_principal_iff]
    exact h.level.mono fun i hi => he i ⟨hi.1, hi.2.2⟩
  let j : (∀ i, B i) → Πʳ i, [G i, K i]_[principal S] := fun x =>
    ⟨fun i => (x i).val, fun i hi => by
      change (x i).val ∈ (K i : Set (G i))
      rw [← show B i = (K i : Set (G i)) from hi]
      exact (x i).property⟩
  have hj : Continuous j := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  have : ∀ i, CompactSpace (B i) := fun i => isCompact_iff_compactSpace.mp (hB i)
  let p := RestrictedProduct.inclusion G (fun i => (K i : Set (G i))) hS ∘ j
  refine ⟨Set.range p, isCompact_range ((RestrictedProduct.continuous_inclusion hS).comp hj), ?_⟩
  intro g hg
  have hn (i : ι) : f i (g i) ≠ 0 := by
    have ht := eventually_cofinite.mp g.eventually
    obtain ⟨T, hT, hsT, hi⟩ := (h.product.and ((eventually_ge_atTop ht.toFinset).and
      (eventually_ge_atTop ({i} : Finset ι)))).exists
    rw [hT g (fun k hk => of_not_not fun hno => hk (hsT (ht.mem_toFinset.mpr hno)))] at hg
    exact Finset.prod_ne_zero_iff.mp hg i (hi (Finset.mem_singleton_self i))
  choose z x hx hz using fun i => hs i (g i) (hn i)
  let y := p (fun i => ⟨x i, hx i⟩)
  refine ⟨g * y⁻¹, ?_, y, ⟨_, rfl⟩, by group⟩
  intro i
  change g i * (x i)⁻¹ ∈ Subgroup.center (G i)
  rw [hz i, mul_inv_cancel_right]
  exact (z i).property

end IsKPRestrictedTest
end Langlands.KazhdanPatterson
