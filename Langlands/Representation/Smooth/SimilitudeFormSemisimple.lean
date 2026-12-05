import Langlands.Representation.Archimedean.GKModuleOrthogonal
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Semisimple

/-!
# Semisimplicity from a definite form on which the group acts by similitudes

Let `ρ` be a representation of a group `G` on a complex vector space `V`, and let `B` be a
sesquilinear form on `V` with `B v v = 0 → v = 0`, on which every `g ∈ G` acts by similitudes:
`B (ρ g v) (ρ g w) = c B v w` for a scalar `c` (which may depend on `g`, `v` and `w`). Let `𝒦`
be a family of subgroups such that every vector is fixed by a member of `𝒦`, and any two members
`K, L` contain a member `K'` of `𝒦` normalized by `K`. If `V` is covered by `G`-stable subspaces
`M i` whose `K`-fixed vectors are finite-dimensional for every `K ∈ 𝒦`, then `ρ` is semisimple
(`isSemisimpleRepresentation_of_similitudeForm`).

See `SimilitudeFormSemisimple.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.SimilitudeFormSemisimple

open Langlands.Archimedean.ComplexTemperedComplement

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)

private theorem mem_fixedVectors_iff {K : Subgroup G} {v : V} :
    v ∈ fixedVectors ρ K ↔ ∀ k ∈ K, ρ k v = v :=
  ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k.1 k.2⟩

/-- If `g` acts on `B` by similitudes (`B (ρ g v) (ρ g w)` is a multiple of `B v w` for all `v, w`)
and `g⁻¹` preserves `U`, then `g` preserves the left orthogonal of `U`. -/
theorem apply_mem_orth {g : G} (hg : ∀ v w, ∃ c : ℂ, B (ρ g v) (ρ g w) = c * B v w)
    {U : Submodule ℂ V} (hU : ∀ x ∈ U, ρ g⁻¹ x ∈ U) {x : V} (hx : x ∈ orth B U) :
    ρ g x ∈ orth B U := by
  intro y hy
  have h1 : ρ g (ρ g⁻¹ y) = y := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  obtain ⟨c, hc⟩ := hg x (ρ g⁻¹ y)
  rw [← h1, hc, hx _ (hU y hy), mul_zero]

variable (hB : ∀ v, B v v = 0 → v = 0)
  (hsim : ∀ g v w, ∃ c : ℂ, B (ρ g v) (ρ g w) = c * B v w)
  (𝒦 : Set (Subgroup G))
  (hfix : ∀ v, ∃ K ∈ 𝒦, v ∈ fixedVectors ρ K)
  (hrefine : ∀ K ∈ 𝒦, ∀ L ∈ 𝒦, ∃ K' ∈ 𝒦, K' ≤ K ⊓ L ∧ ∀ k ∈ K, ∀ x ∈ K', k * x * k⁻¹ ∈ K')

include hB hsim hfix hrefine in
/-- **Orthogonal complements inside an admissible piece.** Let `N` be a `G`-stable subspace whose
`K`-fixed vectors are finite-dimensional for every `K ∈ 𝒦`, and let `W ≤ N` be `G`-stable. Then
`N` is the sum of `W` and the vectors of `N` left orthogonal to `W`. -/
theorem sup_orth_inf_eq (N : Submodule ℂ V)
    (hN : ∀ g, ∀ v ∈ N, ρ g v ∈ N)
    (hfin : ∀ K ∈ 𝒦, FiniteDimensional ℂ ↥(N ⊓ fixedVectors ρ K))
    (W : Submodule ℂ V) (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W) (hWN : W ≤ N) :
    W ⊔ (orth B W ⊓ N) = N := by
  refine le_antisymm (sup_le hWN inf_le_right) ?_
  intro x hx
  obtain ⟨K, hK, hxK⟩ := hfix x
  let X := W ⊓ (N ⊓ fixedVectors ρ K)
  have : FiniteDimensional ℂ ↥(N ⊓ fixedVectors ρ K) := hfin K hK
  have : FiniteDimensional ℂ X := Submodule.finiteDimensional_of_le inf_le_right
  let p := orthProj B hB X x
  have hp : p ∈ X := orthProj_mem B hB X x
  have hy : x - p ∈ orth B X := sub_orthProj_mem B hB X x
  have hyK : x - p ∈ fixedVectors ρ K := (fixedVectors ρ K).sub_mem hxK hp.2.2
  have hyN : x - p ∈ N := N.sub_mem hx hp.2.1
  have hyW : x - p ∈ orth B W := by
    intro w hw
    obtain ⟨L, hL, hwL⟩ := hfix w
    obtain ⟨K', hK', hle, hnorm⟩ := hrefine K hK L hL
    let X' := W ⊓ (N ⊓ fixedVectors ρ K')
    have : FiniteDimensional ℂ ↥(N ⊓ fixedVectors ρ K') := hfin K' hK'
    have : FiniteDimensional ℂ X' := Submodule.finiteDimensional_of_le inf_le_right
    let p' := orthProj B hB X' (x - p)
    have hp' : p' ∈ X' := orthProj_mem B hB X' (x - p)
    have hyp' : x - p - p' ∈ orth B X' := sub_orthProj_mem B hB X' (x - p)
    -- the elements of `K` normalize `K'`, hence preserve `X'`
    have hX'stable (k : G) (hk : k ∈ K) (z : V) (hz : z ∈ X') : ρ k z ∈ X' := by
      refine ⟨hW k z hz.1, hN k z hz.2.1, ?_⟩
      show ρ k z ∈ fixedVectors ρ K'
      refine (mem_fixedVectors_iff ρ).mpr ?_
      intro k' hk'
      have hconj : k⁻¹ * k' * k⁻¹⁻¹ ∈ K' := hnorm k⁻¹ (K.inv_mem hk) k' hk'
      rw [inv_inv] at hconj
      have hz' := (mem_fixedVectors_iff ρ).mp hz.2.2 _ hconj
      calc ρ k' (ρ k z) = ρ k (ρ (k⁻¹ * k' * k) z) := by
            rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
            congr 2
            group
        _ = ρ k z := by rw [hz']
    -- the projection `p'` is fixed by `K`
    have hp'K : p' ∈ fixedVectors ρ K := by
      refine (mem_fixedVectors_iff ρ).mpr ?_
      intro k hk
      refine orthProj_unique B hB X' (hX'stable k hk p' hp') hp' ?_ hyp'
      have hk1 : ρ k (x - p) = x - p := (mem_fixedVectors_iff ρ).mp hyK k hk
      have h := apply_mem_orth ρ B (hsim k) (U := X')
        (fun z hz => hX'stable k⁻¹ (K.inv_mem hk) z hz) hyp'
      rwa [map_sub, hk1] at h
    have hp'X : p' ∈ X := ⟨hp'.1, hp'.2.1, hp'K⟩
    have h0 : B (x - p) p' = 0 := hy p' hp'X
    have h1 : B (x - p - p') p' = 0 := hyp' p' hp'
    rw [map_sub, LinearMap.sub_apply, h0, zero_sub, neg_eq_zero] at h1
    have hp'0 : p' = 0 := hB p' h1
    have hwX' : w ∈ X' := ⟨hw, hWN hw, (mem_fixedVectors_iff ρ).mpr fun k hk =>
      (mem_fixedVectors_iff ρ).mp hwL k (hle hk).2⟩
    have h2 := hyp' w hwX'
    rwa [hp'0, sub_zero] at h2
  have hxe : x = p + (x - p) := by abel
  rw [hxe]
  exact Submodule.add_mem_sup hp.1 ⟨hyW, hyN⟩

include hB hsim hfix hrefine in
/-- **Semisimplicity from a definite form on which the group acts by similitudes.** If a
representation carries a definite sesquilinear form on which every group element acts by
similitudes (`B (ρ g v) (ρ g w)` is a multiple of `B v w`), every vector is fixed by a member of
a family `𝒦` of subgroups in which any two members contain a third normalized by the first, and
the space is covered by `G`-stable subspaces with finite-dimensional `K`-fixed vectors for every
`K ∈ 𝒦`, then the representation is semisimple. -/
theorem isSemisimpleRepresentation_of_similitudeForm {ι : Type*} (M : ι → Submodule ℂ V)
    (hM : ∀ i g, ∀ v ∈ M i, ρ g v ∈ M i) (hcover : ∀ v, ∃ i, v ∈ M i)
    (hfin : ∀ i, ∀ K ∈ 𝒦, FiniteDimensional ℂ ↥(M i ⊓ fixedVectors ρ K)) :
    Representation.IsSemisimpleRepresentation ρ := by
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  let Mi (i : ι) : Subrepresentation ρ := ⟨M i, fun g _ hv => hM i g _ hv⟩
  let p (i : ι) : Submodule (MonoidAlgebra ℂ G) ρ.asModule := (Mi i).asSubmodule
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := p) (fun i => ?_) ?_
  · rw [isSemisimpleModule_iff, (p i).mapIic.complementedLattice_iff]
    refine ⟨fun a => ?_⟩
    let S : Subrepresentation ρ := Subrepresentation.ofSubmodule' a.1
    have hSN : S.toSubmodule ≤ M i := fun v hv => a.2 hv
    let W' : Subrepresentation ρ :=
      ⟨orth B S.toSubmodule ⊓ M i, fun g v hv =>
        ⟨apply_mem_orth ρ B (hsim g) (fun z hz => S.apply_mem_toSubmodule g⁻¹ hz) hv.1,
          hM i g v hv.2⟩⟩
    have hsup := sup_orth_inf_eq ρ B hB hsim 𝒦 hfix hrefine (M i) (hM i) (hfin i)
      S.toSubmodule (fun g v hv => S.apply_mem_toSubmodule g hv) hSN
    have hinf : S.toSubmodule ⊓ (orth B S.toSubmodule ⊓ M i) = ⊥ := by
      rw [← inf_assoc, inf_orth_eq_bot B hB, bot_inf_eq]
    refine ⟨⟨W'.asSubmodule, fun v hv => hv.2⟩, ?_, ?_⟩
    · rw [disjoint_iff]
      apply Subtype.ext
      apply le_antisymm _ bot_le
      intro v hv
      have hv' : v ∈ S.toSubmodule ⊓ (orth B S.toSubmodule ⊓ M i) := ⟨hv.1, hv.2⟩
      rw [hinf] at hv'
      exact hv'
    · rw [codisjoint_iff]
      apply Subtype.ext
      show a.1 ⊔ W'.asSubmodule = p i
      refine le_antisymm (sup_le a.2 fun v hv => hv.2) ?_
      intro v hv
      have hv' : v ∈ S.toSubmodule ⊔ (orth B S.toSubmodule ⊓ M i) := by
        rw [hsup]
        exact hv
      obtain ⟨y, hy, z, hz, rfl⟩ := (Submodule.mem_sup (R := ℂ) (M := V)).mp hv'
      exact Submodule.add_mem_sup (S := a.1) (T := W'.asSubmodule) (s := y) (t := z) hy hz
  · rw [eq_top_iff]
    intro v _
    obtain ⟨i, hi⟩ := hcover v
    exact Submodule.mem_iSup_of_mem (p := p) i hi

end Langlands.SimilitudeFormSemisimple
