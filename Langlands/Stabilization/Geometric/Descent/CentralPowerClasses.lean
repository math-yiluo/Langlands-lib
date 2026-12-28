import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.Set.Finite.Lattice

/-! # Geometric translations whose powers are rational units -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.Descent

variable {U V : Type*} [CommGroup U] [CommGroup V]

/-- Classes modulo the given units with an `n`th power in those units. -/
def powerClasses (f : U →* V) (n : ℕ) : Subgroup (V ⧸ f.range) :=
  (powMonoidHom n).ker

theorem mem_powerClasses (f : U →* V) (n : ℕ) (v : V) :
    QuotientGroup.mk' f.range v ∈ powerClasses f n ↔ v ^ n ∈ f.range := by
  change QuotientGroup.mk' f.range v ^ n = 1 ↔ _
  rw [← map_pow]
  exact QuotientGroup.eq_one_iff _

private theorem finite_roots {n : ℕ} (ht : Finite (powMonoidHom (α := V) n).ker) (a : V) :
    {v : V | v ^ n = a}.Finite := by
  by_cases h : ∃ w : V, w ^ n = a
  · obtain ⟨w, rfl⟩ := h
    let t := (powMonoidHom (α := V) n).ker
    have hf : (t : Set V).Finite := Set.finite_coe_iff.mp ht
    refine (hf.image (· * w)).subset ?_
    intro v hv
    refine ⟨v / w, ?_, div_mul_cancel _ _⟩
    change (v / w) ^ n = 1
    rw [div_pow, show v ^ n = w ^ n from hv, div_self']
  · exact Set.finite_empty.subset fun v hv => (h ⟨v, hv⟩).elim

/-- It suffices to bound the torsion in the geometric group and to have finite
power index in the unit group. No finiteness is needed for the entire quotient. -/
theorem finite_powerClasses_of_index (f : U →* V) {n : ℕ}
    (hu : (powMonoidHom (α := U) n).range.FiniteIndex)
    (ht : Finite (powMonoidHom (α := V) n).ker) : Finite (powerClasses f n) := by
  let H := (powMonoidHom (α := U) n).range
  let : Finite (U ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.mp hu
  choose r hr using QuotientGroup.mk'_surjective H
  let roots (c : U ⧸ H) := {v : V | v ^ n = f (r c)}
  have hf : (⋃ c, roots c).Finite := Set.finite_iUnion fun c => finite_roots ht _
  apply Set.finite_coe_iff.mpr
  refine (hf.image (QuotientGroup.mk' f.range)).subset ?_
  intro c hc
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective f.range c
  obtain ⟨u, hu⟩ := (mem_powerClasses f n v).mp hc
  let d := QuotientGroup.mk' H u
  have he : u / r d ∈ H := QuotientGroup.eq_iff_div_mem.mp (hr d).symm
  obtain ⟨b, hb⟩ := he
  change b ^ n = u / r d at hb
  refine ⟨v / f b, Set.mem_iUnion.mpr ⟨d, ?_⟩, ?_⟩
  · change (v / f b) ^ n = f (r d)
    rw [div_pow, ← hu, ← map_pow, hb, map_div, div_div_cancel]
  · rw [map_div, show QuotientGroup.mk' f.range (f b) = 1 from
      (QuotientGroup.eq_one_iff _).mpr ⟨b, rfl⟩, div_one]

theorem finite_powerClasses (f : U →* V) [Group.FG U] {n : ℕ} (hn : n ≠ 0)
    (ht : Finite (powMonoidHom (α := V) n).ker) : Finite (powerClasses f n) :=
  finite_powerClasses_of_index f (Subgroup.finiteIndex_range_powMonoidHom_of_fg U hn) ht

end Langlands.Stabilization.Geometric.Descent
