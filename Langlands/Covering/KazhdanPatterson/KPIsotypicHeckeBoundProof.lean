import Langlands.Covering.KazhdanPatterson.KPIsotypicHeckeBoundStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.UnitaryOccurrence
open scoped InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 700000 in
private theorem bound_of_intertwining {V F : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] {ι : Type} (j : ι → F →ₗ[ℂ] V)
    (A : Subalgebra ℂ (V →L[ℂ] V))
    (hA : ∀ a ∈ A, ∃ t : Module.End ℂ F, ∀ i x, a (j i x) = j i (t x))
    (hd : ∀ a : V →L[ℂ] V, (∀ i x, a (j i x) = 0) → a = 0) :
    FiniteDimensional ℂ A ∧ Module.finrank ℂ A ≤ Module.finrank ℂ F ^ 2 := by
  let R : Submodule ℂ (A × Module.End ℂ F) :=
    { carrier := {u | ∀ i x, u.1.val (j i x) = j i (u.2 x)}
      zero_mem' := fun i x => (map_zero (j i)).symm
      add_mem' := by
        intro u v hu hv i x
        change u.1.val (j i x) + v.1.val (j i x) = j i (u.2 x + v.2 x)
        rw [hu i x, hv i x, map_add]
      smul_mem' := by
        intro c u hu i x
        change c • u.1.val (j i x) = j i (c • u.2 x)
        rw [hu i x, map_smul] }
  let s := (LinearMap.snd ℂ A (Module.End ℂ F)).comp R.subtype
  let f : R →ₗ[ℂ] A := (LinearMap.fst ℂ A (Module.End ℂ F)).comp R.subtype
  have hs : Function.Injective s := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change u.val.2 = 0 at hu
    refine Subtype.ext (Prod.ext (Subtype.ext (hd u.val.1.val ?_)) hu)
    intro i x
    rw [u.property i x, hu, LinearMap.zero_apply, map_zero]
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨t, ht⟩ := hA _ a.property
    exact ⟨⟨(a, t), ht⟩, rfl⟩
  have : FiniteDimensional ℂ R := FiniteDimensional.of_injective s hs
  have hfd : FiniteDimensional ℂ A := FiniteDimensional.of_surjective (V := R) (V₂ := A) (K := ℂ) f hf
  have hle := LinearMap.finrank_le_finrank_of_surjective (f := f) hf
  refine ⟨hfd, hle.trans ?_⟩
  simpa only [Module.End, Module.finrank_linearMap, pow_two] using
    LinearMap.finrank_le_finrank_of_injective hs

private theorem scalar_of_small_algebra {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : Subalgebra ℂ (V →L[ℂ] V)) [FiniteDimensional ℂ A] (hA : Module.finrank ℂ A ≤ 1) :
    ∀ a ∈ A, ∃ c : ℂ, a = c • 1 := by
  intro a ha
  let t : A := ⟨a, ha⟩
  cases subsingleton_or_nontrivial A with
  | inl h => exact ⟨1, congrArg Subtype.val (h.elim t ((1 : ℂ) • (1 : A)))⟩
  | inr h =>
    have he := (finrank_eq_one_iff_of_nonzero (K := ℂ) (1 : A) one_ne_zero).mp
      (le_antisymm hA (Module.finrank_pos (R := ℂ) (M := A)))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (he.ge (Submodule.mem_top (x := t)))
    exact ⟨c, congrArg Subtype.val hc.symm⟩

set_option maxHeartbeats 650000 in
/-- The bound on a compressed isotypic action is independent of multiplicity. -/
theorem kpIsotypicHeckeBound : KPIsotypicHeckeBoundStatement := by
  intro G _ _ _ E _ _ _ π hπ W _ _ τ hτ Hom hd K hK
  let F := fixedVectors τ K.toSubgroup
  let V := fixedSpace π K.toSubgroup
  let A := heckeAlgebra π K.toSubgroup
  have : FiniteDimensional ℂ F := hτ.2 K
  let av : W →ₗ[ℂ] F := (Compact.averageMap τ hτ.1 K hK).codRestrict F
    (Compact.averageMap_mem_fixedVectors τ hτ.1 K hK)
  have hmem (i : Hom) (x : F) : i.val x ∈ V := by
    apply mem_fixedSpace.mpr
    intro k hk
    have hx : ∀ k : K.toSubgroup, τ k.val x.val = x.val := by
      have hx := x.property
      unfold F fixedVectors at hx
      rw [Representation.mem_invariants] at hx
      exact hx
    rw [← i.property, hx ⟨k, hk⟩]
  let j : Hom → F →ₗ[ℂ] V := fun i => (i.val.comp F.subtype).codRestrict V (hmem i)
  have hj (i : Hom) (w : W) : j i (av w) = proj π K.toSubgroup (i.val w) :=
    Subtype.ext (map_averageMap hπ τ hτ.1 K hK i.val i.property w)
  let D : Subalgebra ℂ (V →L[ℂ] V) :=
    { carrier := {a | ∃ t : Module.End ℂ F, ∀ i x, a (j i x) = j i (t x)}
      algebraMap_mem' := fun c => ⟨c • 1, fun i x => (map_smul (j i) c x).symm⟩
      add_mem' := by
        rintro a b ⟨s, hs⟩ ⟨t, ht⟩
        exact ⟨s + t, fun i x => by rw [add_apply, hs, ht, LinearMap.add_apply, map_add]⟩
      mul_mem' := by
        rintro a b ⟨s, hs⟩ ⟨t, ht⟩
        refine ⟨s * t, fun i x => ?_⟩
        change a (b (j i x)) = j i (s (t x))
        rw [ht, hs] }
  have hle : A.toSubalgebra ≤ D := by
    apply heckeAlgebra_le hπ
    intro g
    refine ⟨av.comp ((τ g).comp F.subtype), fun i x => ?_⟩
    change proj π K.toSubgroup (π g (i.val x)) = j i (av (τ g x))
    rw [hj, i.property]
  have hdet (a : V →L[ℂ] V) (ha : ∀ i x, a (j i x) = 0) : a = 0 := by
    let b := a.comp (proj π K.toSubgroup)
    have hsub : (⨆ T ∈ Hom, LinearMap.range T) ≤ b.ker := by
      refine iSup₂_le fun T hT => ?_
      rintro _ ⟨w, rfl⟩
      change a (proj π K.toSubgroup (T w)) = 0
      rw [← hj ⟨T, hT⟩, ha]
    have h := Submodule.topologicalClosure_minimal _ hsub b.isClosed_ker
    rw [hd] at h
    apply ContinuousLinearMap.ext
    intro v
    have hv : a (proj π K.toSubgroup v.val) = 0 := h Submodule.mem_top
    rwa [proj_coe] at hv
  obtain ⟨hfd, hbound⟩ := bound_of_intertwining j A.toSubalgebra (fun _ ha => hle ha) hdet
  refine ⟨hfd, hbound, fun hd' => scalar_of_small_algebra A.toSubalgebra (hbound.trans ?_)⟩
  exact pow_le_one₀ (Nat.zero_le _) hd'

end Langlands.KazhdanPatterson
