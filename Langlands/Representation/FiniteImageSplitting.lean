import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Fixed vectors and coinvariant kernels of a subgroup with finite image

For a representation `ρ` of a group `G` on a vector space `V` and a subgroup `S`, write
`V^S = fixedVectors ρ S` and `I(S) = Representation.Coinvariants.ker (ρ.comp S.subtype)`, the
span of the vectors `ρ g v - v` with `g ∈ S`. Both depend only on the image `ρ '' S`. When this
image is finite and the coefficient field has characteristic zero, averaging over the image
gives a projection of `V` onto `V^S` with kernel `I(S)`, so `V = V^S ⊕ I(S)`. Both submodules
are preserved by intertwiners and, for a normal subgroup, by the whole group.
-/

namespace Langlands.FiniteImageSplitting

open Representation

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

section Basic

variable {ρ : Representation k G V} {S T : Subgroup G}

theorem mem_fixedVectors_iff {v : V} :
    v ∈ fixedVectors ρ S ↔ ∀ g ∈ S, ρ g v = v := by
  unfold fixedVectors
  rw [mem_invariants]
  exact ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g g.2⟩

theorem sub_mem_coinvariantsKer {g : G} (hg : g ∈ S) (v : V) :
    ρ g v - v ∈ Coinvariants.ker (ρ.comp S.subtype) :=
  Coinvariants.sub_mem_ker (ρ := ρ.comp S.subtype) ⟨g, hg⟩ v

theorem coinvariantsKer_le_iff {U : Submodule k V} :
    Coinvariants.ker (ρ.comp S.subtype) ≤ U ↔ ∀ g ∈ S, ∀ v : V, ρ g v - v ∈ U := by
  unfold Coinvariants.ker
  rw [Submodule.span_le, Set.range_subset_iff]
  constructor
  · intro h g hg v
    exact h (⟨g, hg⟩, v)
  · rintro h ⟨⟨g, hg⟩, v⟩
    exact h g hg v

theorem fixedVectors_le_of_image_subset (h : ρ '' (S : Set G) ⊆ ρ '' (T : Set G)) :
    fixedVectors ρ T ≤ fixedVectors ρ S := by
  intro v hv
  rw [mem_fixedVectors_iff] at hv ⊢
  intro g hg
  obtain ⟨t, ht, hte⟩ := h ⟨g, hg, rfl⟩
  rw [← hte]
  exact hv t ht

theorem coinvariantsKer_le_of_image_subset (h : ρ '' (S : Set G) ⊆ ρ '' (T : Set G)) :
    Coinvariants.ker (ρ.comp S.subtype) ≤ Coinvariants.ker (ρ.comp T.subtype) := by
  rw [coinvariantsKer_le_iff]
  intro g hg v
  obtain ⟨t, ht, hte⟩ := h ⟨g, hg, rfl⟩
  rw [← hte]
  exact sub_mem_coinvariantsKer ht v

theorem fixedVectors_eq_of_image_eq (h : ρ '' (S : Set G) = ρ '' (T : Set G)) :
    fixedVectors ρ S = fixedVectors ρ T :=
  le_antisymm (fixedVectors_le_of_image_subset h.symm.le) (fixedVectors_le_of_image_subset h.le)

theorem coinvariantsKer_eq_of_image_eq (h : ρ '' (S : Set G) = ρ '' (T : Set G)) :
    Coinvariants.ker (ρ.comp S.subtype) = Coinvariants.ker (ρ.comp T.subtype) :=
  le_antisymm (coinvariantsKer_le_of_image_subset h.le)
    (coinvariantsKer_le_of_image_subset h.symm.le)

theorem fixedVectors_antitone (h : S ≤ T) : fixedVectors ρ T ≤ fixedVectors ρ S :=
  fixedVectors_le_of_image_subset (Set.image_mono h)

theorem coinvariantsKer_mono (h : S ≤ T) :
    Coinvariants.ker (ρ.comp S.subtype) ≤ Coinvariants.ker (ρ.comp T.subtype) :=
  coinvariantsKer_le_of_image_subset (Set.image_mono h)

theorem fixedVectors_eq_top_iff : fixedVectors ρ S = ⊤ ↔ ∀ g ∈ S, ρ g = 1 := by
  constructor
  · intro h g hg
    ext v
    have hv : v ∈ fixedVectors ρ S := h ▸ Submodule.mem_top
    exact (mem_fixedVectors_iff.1 hv) g hg
  · intro h
    refine eq_top_iff.2 fun v _ => mem_fixedVectors_iff.2 fun g hg => ?_
    rw [h g hg, Module.End.one_apply]

theorem coinvariantsKer_eq_bot_iff :
    Coinvariants.ker (ρ.comp S.subtype) = ⊥ ↔ ∀ g ∈ S, ρ g = 1 := by
  rw [← le_bot_iff, coinvariantsKer_le_iff]
  constructor
  · intro h g hg
    ext v
    have := h g hg v
    rw [Submodule.mem_bot, sub_eq_zero] at this
    exact this
  · intro h g hg v
    rw [h g hg, Module.End.one_apply, sub_self]
    exact Submodule.zero_mem _

/-- An element normalizing `S` preserves `V^S`; this is stated for a normal subgroup. -/
theorem apply_mem_fixedVectors [S.Normal] (g : G) {v : V} (hv : v ∈ fixedVectors ρ S) :
    ρ g v ∈ fixedVectors ρ S := by
  rw [mem_fixedVectors_iff] at hv ⊢
  intro s hs
  have hc : g⁻¹ * s * g ∈ S := by
    simpa using (inferInstance : S.Normal).conj_mem s hs g⁻¹
  have : s * g = g * (g⁻¹ * s * g) := by group
  rw [← Module.End.mul_apply, ← map_mul, this, map_mul, Module.End.mul_apply, hv _ hc]

/-- An element normalizing `S` preserves `I(S)`; this is stated for a normal subgroup. -/
theorem apply_mem_coinvariantsKer [S.Normal] (g : G) {v : V}
    (hv : v ∈ Coinvariants.ker (ρ.comp S.subtype)) :
    ρ g v ∈ Coinvariants.ker (ρ.comp S.subtype) := by
  have hle : Coinvariants.ker (ρ.comp S.subtype) ≤
      (Coinvariants.ker (ρ.comp S.subtype)).comap (ρ g) := by
    rw [coinvariantsKer_le_iff]
    intro s hs w
    rw [Submodule.mem_comap, map_sub]
    have hc : g * s * g⁻¹ ∈ S := (inferInstance : S.Normal).conj_mem s hs g
    have : g * s = g * s * g⁻¹ * g := by group
    rw [← Module.End.mul_apply, ← map_mul, this, map_mul, Module.End.mul_apply]
    exact sub_mem_coinvariantsKer hc _
  exact hle hv

end Basic

section Intertwining

variable {ρ : Representation k G V} {σ : Representation k G W}

theorem map_fixedVectors_le (φ : ρ.IntertwiningMap σ) (S : Subgroup G) :
    (fixedVectors ρ S).map φ.toLinearMap ≤ fixedVectors σ S := by
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, mem_fixedVectors_iff] at hv
  rw [mem_fixedVectors_iff]
  intro g hg
  rw [IntertwiningMap.toLinearMap_apply, ← IntertwiningMap.isIntertwining, hv g hg]

theorem map_coinvariantsKer_le (φ : ρ.IntertwiningMap σ) (S : Subgroup G) :
    (Coinvariants.ker (ρ.comp S.subtype)).map φ.toLinearMap ≤
      Coinvariants.ker (σ.comp S.subtype) := by
  rw [Submodule.map_le_iff_le_comap, coinvariantsKer_le_iff]
  intro g hg v
  rw [Submodule.mem_comap, map_sub, IntertwiningMap.toLinearMap_apply,
    IntertwiningMap.toLinearMap_apply, IntertwiningMap.isIntertwining]
  exact sub_mem_coinvariantsKer hg _

end Intertwining

section Splitting

variable [CharZero k] {ρ : Representation k G V} {S : Subgroup G}

/-- If `ρ` has finite image on `S` and the characteristic is zero, then
`V = V^S ⊕ I(S)`: the average of the finitely many operators `ρ g`, `g ∈ S`, is a projection
onto `V^S` with kernel `I(S)`. -/
theorem isCompl_fixedVectors_coinvariantsKer (hS : (ρ '' (S : Set G)).Finite) :
    IsCompl (fixedVectors ρ S) (Coinvariants.ker (ρ.comp S.subtype)) := by
  classical
  set F := hS.toFinset with hF
  have memF : ∀ x, x ∈ F ↔ ∃ g ∈ S, ρ g = x := by
    intro x
    rw [hF, Set.Finite.mem_toFinset, Set.mem_image]
    simp only [SetLike.mem_coe]
  have hne : (F.card : k) ≠ 0 := by
    have : 0 < F.card := Finset.card_pos.mpr ⟨ρ 1, (memF _).2 ⟨1, S.one_mem, rfl⟩⟩
    exact_mod_cast this.ne'
  have left : ∀ g ∈ S, ∀ v : V, ∑ x ∈ F, ρ g (x v) = ∑ x ∈ F, x v := by
    intro g hg v
    refine Finset.sum_nbij' (fun x => ρ g * x) (fun x => ρ g⁻¹ * x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h, hh, rfl⟩ := (memF x).1 hx
      exact (memF _).2 ⟨g * h, S.mul_mem hg hh, map_mul _ _ _⟩
    · intro x hx
      obtain ⟨h, hh, rfl⟩ := (memF x).1 hx
      exact (memF _).2 ⟨g⁻¹ * h, S.mul_mem (S.inv_mem hg) hh, map_mul _ _ _⟩
    · intro x _
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    · intro x _
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    · intro x _
      rfl
  have right : ∀ g ∈ S, ∀ v : V, ∑ x ∈ F, x (ρ g v) = ∑ x ∈ F, x v := by
    intro g hg v
    refine Finset.sum_nbij' (fun x => x * ρ g) (fun x => x * ρ g⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h, hh, rfl⟩ := (memF x).1 hx
      exact (memF _).2 ⟨h * g, S.mul_mem hh hg, map_mul _ _ _⟩
    · intro x hx
      obtain ⟨h, hh, rfl⟩ := (memF x).1 hx
      exact (memF _).2 ⟨h * g⁻¹, S.mul_mem hh (S.inv_mem hg), map_mul _ _ _⟩
    · intro x _
      rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    · intro x _
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    · intro x _
      rfl
  let e : V →ₗ[k] V := (F.card : k)⁻¹ • ∑ x ∈ F, x
  have he : ∀ v, e v = (F.card : k)⁻¹ • ∑ x ∈ F, x v := by
    intro v
    simp only [e, LinearMap.smul_apply, LinearMap.sum_apply]
  have he_fix : ∀ v, e v ∈ fixedVectors ρ S := by
    intro v
    rw [mem_fixedVectors_iff]
    intro g hg
    rw [he, map_smul, map_sum, left g hg v]
  have he_id : ∀ v ∈ fixedVectors ρ S, e v = v := by
    intro v hv
    rw [mem_fixedVectors_iff] at hv
    have hsum : ∑ x ∈ F, x v = ∑ _x ∈ F, v := by
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨h, hh, rfl⟩ := (memF x).1 hx
      exact hv h hh
    rw [he, hsum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hne,
      one_smul]
  have he_ker : Coinvariants.ker (ρ.comp S.subtype) ≤ LinearMap.ker e := by
    rw [coinvariantsKer_le_iff]
    intro g hg v
    rw [LinearMap.mem_ker, map_sub, he, he, right g hg v, sub_self]
  have hsub : ∀ v, v - e v ∈ Coinvariants.ker (ρ.comp S.subtype) := by
    intro v
    have hv : v - e v = (F.card : k)⁻¹ • ∑ x ∈ F, -(x v - v) := by
      have : (F.card : k)⁻¹ • ((F.card : k) • v) = v := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [he]
      simp only [neg_sub, Finset.sum_sub_distrib, Finset.sum_const, smul_sub,
        ← Nat.cast_smul_eq_nsmul k, this]
    rw [hv]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x hx => ?_)
    obtain ⟨h, hh, rfl⟩ := (memF x).1 hx
    exact Submodule.neg_mem _ (sub_mem_coinvariantsKer hh v)
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro w hw1 hw2
    rw [← he_id w hw1]
    exact he_ker hw2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    exact Submodule.mem_sup.2 ⟨e v, he_fix v, v - e v, hsub v, add_sub_cancel _ _⟩

end Splitting

end Langlands.FiniteImageSplitting
