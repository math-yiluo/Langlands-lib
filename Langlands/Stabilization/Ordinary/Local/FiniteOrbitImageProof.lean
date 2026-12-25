import Langlands.Stabilization.Ordinary.Local.FiniteOrbitImage
import Langlands.Stabilization.Ordinary.Local.BaireOrbitPatchProof
import Langlands.Stabilization.Ordinary.Local.OpenOrbitImageProof
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Removing one orbit and lifting generators -/

open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

private theorem lift_generators {M : Type} [AddCommGroup M] [Module ℂ M]
    {V : Type u} [AddCommGroup V] [Module ℂ V] (q : M →ₗ[ℂ] V) (w : V)
    (n : ℕ) (h : let P := Submodule.span ℂ ({w} : Set V)
                 ∃ S : Finset (V ⧸ P), S.card ≤ n ∧
                   ∀ f, P.mkQ (q f) ∈ Submodule.span ℂ (S : Set (V ⧸ P))) :
    ∃ T : Finset V, T.card ≤ n + 1 ∧ ∀ f, q f ∈ Submodule.span ℂ (T : Set V) := by
  classical
  let P := Submodule.span ℂ ({w} : Set V)
  obtain ⟨S, hc, hs⟩ := h
  choose b hb using P.mkQ_surjective
  let T := insert w (S.image b)
  let L := Submodule.span ℂ (T : Set V)
  have hp : P ≤ L := by
    apply Submodule.span_le.mpr
    rintro a (rfl : a = w)
    exact Submodule.subset_span (Finset.mem_insert_self _ _)
  have hm : Submodule.span ℂ (S : Set (V ⧸ P)) ≤ L.map P.mkQ := by
    apply Submodule.span_le.mpr
    intro a ha
    exact ⟨b a, Submodule.subset_span (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem b ha)), hb a⟩
  refine ⟨T, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    (Finset.card_image_le.trans hc)), fun f => ?_⟩
  obtain ⟨a, ha, he⟩ := hm (hs f)
  have hd : q f - a ∈ LinearMap.ker P.mkQ := by rw [LinearMap.mem_ker, map_sub, he, sub_self]
  rw [Submodule.ker_mkQ] at hd
  exact (sub_add_cancel (q f) a) ▸ L.add_mem (hp hd) ha

section Orbits

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
  {H : LocalTestData (Sum.inr v : Place F)} {i : H.I}

local notation "O" => orbitPatchSet (H := H) i ⊤

private theorem same_orbit {x a r : (H.C i).points} (hx : x ∈ O r) (ha : a ∈ O r) :
    a ∈ O x := by
  obtain ⟨w, k, hk, h⟩ := hx
  have hx' : H.embed i w * (k⁻¹ * r * k) ∈ O x := h ▸ mem_orbitPatchSet_self
  have hr : r ∈ O x := orbitPatchSet_of_conj hk (by simpa using orbitPatchSet_central hx' w⁻¹)
  obtain ⟨z, y, hy, rfl⟩ := ha
  exact orbitPatchSet_central (orbitPatchSet_conj hr hy) z

private theorem remove_orbit [DecidableEq (H.C i).points]
    {X : Set (H.C i).points} {R : Finset (H.C i).points}
    (hz : ∀ z, ∀ a ∈ X, H.embed i z * a ∈ X) (hy : ∀ y, ∀ a ∈ X, y⁻¹ * a * y ∈ X)
    (hcov : ∀ a ∈ X, ∃ r ∈ R, a ∈ O r) {x r : (H.C i).points} (hx : x ∈ O r) :
    (∀ z, ∀ a ∈ X \ O x, H.embed i z * a ∈ X \ O x) ∧
    (∀ y, ∀ a ∈ X \ O x, y⁻¹ * a * y ∈ X \ O x) ∧
    (∀ a ∈ X \ O x, ∃ t ∈ R.erase r, a ∈ O t) := by
  refine ⟨fun z a ha => ⟨hz z a ha.1, fun h => ha.2 ?_⟩,
    fun y a ha => ⟨hy y a ha.1, fun h => ha.2 (orbitPatchSet_of_conj (Subgroup.mem_top y) h)⟩, ?_⟩
  · simpa using orbitPatchSet_central h z⁻¹
  · intro a ha
    obtain ⟨t, ht, ht'⟩ := hcov a ha.1
    have hne : t ≠ r := by
      rintro rfl
      exact ha.2 (same_orbit hx ht')
    exact ⟨t, Finset.mem_erase.mpr ⟨hne, ht⟩, ht'⟩

private theorem finite_generators [IsTopologicalGroup (H.C i).points]
    [T2Space (H.C i).points] [LocallyCompactSpace (H.C i).points]
    [TotallyDisconnectedSpace (H.C i).points] [SigmaCompactSpace (H.C i).points]
    (hZ : IsSigmaCompact (Set.range (H.embed i))) (R : Finset (H.C i).points) :
    ∀ X : Set (H.C i).points, IsClosed X →
    (∀ z, ∀ a ∈ X, H.embed i z * a ∈ X) → (∀ y, ∀ a ∈ X, y⁻¹ * a * y ∈ X) →
    (∀ a ∈ X, ∃ r ∈ R, a ∈ O r) →
    ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (q : H.componentTests i →ₗ[ℂ] V),
      (∀ y f, q (conjugateTest (H := H) i y f) = q f) →
      (∀ f : H.componentTests i, (∀ a ∈ X, f.val a = 0) → q f = 0) →
      ∃ T : Finset V, T.card ≤ R.card ∧ ∀ f, q f ∈ Submodule.span ℂ (T : Set V) := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro X hX hz hy hcov V _ _ q hq hzero
    by_cases hne : X.Nonempty
    · obtain ⟨x, hx, K, hc, _, hpatch⟩ := baireOrbitPatch F v H i hZ X hX hne R
        R.finite_toSet.countable hcov
      obtain ⟨hclosed, hopen⟩ := openOrbitImage.{u} F v H i X hX hz hy x hx K hc hpatch
      obtain ⟨w, hw⟩ := hopen V q hq hzero
      obtain ⟨r, hr, hxr⟩ := hcov x hx
      obtain ⟨hz', hy', hcov'⟩ := remove_orbit hz hy hcov hxr
      let P := Submodule.span ℂ ({w} : Set V)
      have he (f : H.componentTests i) (hf : ∀ a ∈ X \ O x, f.val a = 0) :
          (P.mkQ.comp q) f = 0 := by
        obtain ⟨c, h⟩ := hw f hf
        change P.mkQ (q f) = 0
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact Submodule.mem_span_singleton.mpr ⟨c, h.symm⟩
      have hs := ih _ (Finset.erase_ssubset hr) _ hclosed hz' hy' hcov' _ (P.mkQ.comp q)
        (fun y f => by simp only [LinearMap.comp_apply, hq]) he
      rw [← Finset.card_erase_add_one hr]
      exact lift_generators q w _ hs
    · refine ⟨∅, Nat.zero_le _, fun f => ?_⟩
      rw [hzero f (fun a ha => (hne ⟨a, ha⟩).elim)]
      exact Submodule.zero_mem _

end Orbits

/-- Apply the spanning bound to the range of the given invariant linear map. -/
theorem finiteOrbitImage : FiniteOrbitImageStatement.{u} := by
  intro F _ _ v H i _ _ _ _ _ hZ R X hX hz hy hcov V _ _ q hq hzero
  obtain ⟨T, hc, ht⟩ := finite_generators hZ R X hX hz hy hcov V q hq hzero
  have hle : LinearMap.range q ≤ Submodule.span ℂ (T : Set V) := by
    rintro _ ⟨f, rfl⟩
    exact ht f
  exact ⟨FiniteDimensional.of_injective _ (Submodule.inclusion_injective hle),
    (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card T).trans hc)⟩

end Langlands.Stabilization.Ordinary.Local
