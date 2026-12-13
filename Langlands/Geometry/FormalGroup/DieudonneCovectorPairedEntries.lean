import Langlands.Geometry.FormalGroup.DieudonneCovectorLift

/-! # Witt-linear constraints on pairs of covectors -/

noncomputable section

namespace Langlands.DieudonneCovectors

open WittCovector

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
  {A B : Type u} [CommRing A] [Algebra k A] [CharP A p]
  [CommRing B] [Algebra k B] [CharP B p]

attribute [local instance] Full.residueModule

private theorem single_shift_zero (a : A) :
    Full.verschiebung (k := k) (Full.single p k A a) = 0 := by
  apply Full.ext
  intro i
  rw [Full.verschiebung_coeff, Full.single_coeff, ite_eq_right (Nat.succ_ne_zero _),
    Full.coeff_zero]

theorem zeroLift_add_single (x : Full p A) :
    zeroLift p (Full.verschiebung (k := k) x) + Full.single p k A (x.coeff 0) = x := by
  apply Full.ext
  rintro (_ | i)
  · exact coeff_zero_add_single p k _ rfl _
  · rw [← Full.verschiebung_coeff (k := k), map_add, single_shift_zero, add_zero]
    rfl

theorem initial_add_single (x : Full p A) (a : A) :
    (x + Full.single p k A a).coeff 0 = x.coeff 0 + a := by
  conv_lhs => lhs; lhs; rw [← zeroLift_add_single p k x]
  rw [add_assoc, ← map_add, coeff_zero_add_single p k _ rfl]

variable (S : Subalgebra k (A × B)) [CharP S p] (L : Submodule k (A × B))

local notation "π₁" => AlgHom.comp (AlgHom.fst k A B) (Subalgebra.val S)
local notation "π₂" => AlgHom.comp (AlgHom.snd k A B) (Subalgebra.val S)

/-- Pairs obtained from a covector over `S` by adding a single entry from `L`. -/
def pairedEntries : Submodule (WittVector p k) (Full p A × Full p B) where
  carrier := {x | ∃ (z : Full p S) (a : A × B), a ∈ L ∧
    x.1 = Full.map π₁ z + Full.single p k A a.1 ∧
    x.2 = Full.map π₂ z + Full.single p k B a.2}
  zero_mem' := ⟨0, 0, L.zero_mem, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨z,a,ha,hx,hx'⟩ ⟨w,b,hb,hy,hy'⟩
    refine ⟨z+w, a+b, L.add_mem ha hb, ?_, ?_⟩
    · rw [Prod.fst_add, hx, hy, Prod.fst_add, map_add, map_add, add_add_add_comm]
    · rw [Prod.snd_add, hx', hy', Prod.snd_add, map_add, map_add, add_add_add_comm]
  smul_mem' := by
    rintro c x ⟨z,a,ha,hx,hx'⟩
    refine ⟨c • z, c.coeff 0 • a, L.smul_mem _ ha, ?_, ?_⟩
    · rw [Prod.smul_fst, hx, smul_add, map_smul, ← map_smul (Full.single p k A)]
      rfl
    · rw [Prod.smul_snd, hx', smul_add, map_smul, ← map_smul (Full.single p k B)]
      rfl

theorem initial_mem_of_pairedEntries (h : S.toSubmodule ≤ L)
    {x : Full p A × Full p B} (hx : x ∈ pairedEntries p k S L) :
    (x.1.coeff 0, x.2.coeff 0) ∈ L := by
  obtain ⟨z,a,ha,hx,hx'⟩ := hx
  rw [hx, hx', initial_add_single, initial_add_single, Full.map_coeff, Full.map_coeff]
  exact L.add_mem (h (z.coeff 0).property) ha

theorem mem_pairedEntries (x : Full p A × Full p B)
    (h₀ : (x.1.coeff 0, x.2.coeff 0) ∈ L)
    (h : ∀ i, (x.1.coeff (i+1), x.2.coeff (i+1)) ∈ S)
    (n : ℕ) (hn : ∀ i ≥ n, (x.1.coeff i, x.2.coeff i) = (0 : A × B)) :
    x ∈ pairedEntries p k S L := by
  let t : ℕ → S := fun i => ⟨_, h i⟩
  have ht : ∃ T : TailBound S, T.Contains t := by
    refine ⟨⟨⊥, n, 0, by simp⟩, fun i hi => ?_⟩
    change t i ∈ (⊥ : Ideal S)
    exact Ideal.mem_bot.mpr (Subtype.ext (hn (i+1) (Nat.le_succ_of_le hi)))
  let z : Full p S := ⟨t, ht⟩
  refine ⟨zeroLift p z, _, h₀, ?_, ?_⟩
  · have he : Full.map π₁ (zeroLift p z) = zeroLift p (Full.verschiebung (k := k) x.1) := by
      apply Full.ext
      rintro (_ | i) <;> rfl
    rw [he, zeroLift_add_single]
  · have he : Full.map π₂ (zeroLift p z) = zeroLift p (Full.verschiebung (k := k) x.2) := by
      apply Full.ext
      rintro (_ | i) <;> rfl
    rw [he, zeroLift_add_single]

end Langlands.DieudonneCovectors
