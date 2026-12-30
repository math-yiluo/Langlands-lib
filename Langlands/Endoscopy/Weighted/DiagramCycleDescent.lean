import Langlands.Endoscopy.Weighted.DiagramCycleDouble

/-! # Simple root orbits for decreasing the height of a fixed root -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramRootCycle
open Nonstandard Function
open scoped Classical

variable {D : BasedDatum.{0,0,0}} (C : DiagramRootCycle D)

theorem pairingInt (a b : D.I) : D.datum.pairingIn ℤ a b = D.datum.pairing a b :=
  D.datum.algebraMap_pairingIn ℤ a b

theorem pairing_pos_swap {a b : D.I} (h : 0 < D.datum.pairing a b) :
    0 < D.datum.pairing b a := by
  let := Fintype.ofFinite D.I
  rw [← pairingInt] at h ⊢
  exact (D.datum.zero_lt_pairingIn_iff' ℤ).mp h

theorem eq_of_pairing {a b : D.I} (h₁ : 2 ≤ D.datum.pairing a b)
    (h₂ : 2 ≤ D.datum.pairing b a) : a = b := by
  let := Fintype.ofFinite D.I
  have h := D.datum.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed a b
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, pairingInt] at h
  apply (D.datum.pairing_two_two_iff a b).mp
  omega

theorem simple_of_cycle {a b : D.I} (ha : a ∈ D.base.support) (hb : C.perm.SameCycle a b) :
    b ∈ D.base.support := by
  obtain ⟨k,rfl⟩ := hb.exists_nat_pow_eq
  rw [← C.power_perm]
  exact ((C.power k).based a).mp ha

theorem pairing_eq_of_fixed {i a b : D.I} (hi : C.perm i = i) (h : C.perm.SameCycle a b) :
    D.datum.pairing i b = D.datum.pairing i a := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  have hk : (C.perm ^ k) i = i := (show IsFixedPt C.perm i from hi).iterate k
  conv_lhs => lhs; rw [← hk]
  rw [← C.power_perm]
  exact (C.power k).θ.toHom.pairing

theorem exchanged_of_adjacent {i a b : D.I}
    (hi : C.perm i = i) (h : C.perm.SameCycle a b) (hp : 0 < D.datum.pairing i a)
    (hne : a ≠ b) (hn : D.datum.pairing b a ≠ 0) : C.Exchanged i := by
  have p₁ : D.datum.pairing b a = -1 := by
    have := C.pairing_nonpos h hne.symm
    have := C.pairing_ge h hne.symm
    omega
  let c := D.datum.reflectionPerm a b
  have hc : D.datum.root c = D.datum.root a + D.datum.root b := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, p₁,
      neg_one_smul, sub_neg_eq_add, add_comm]
  have p₂ := C.pairing_of_sum h.symm (hc.trans (add_comm _ _))
  have hc' : D.datum.coroot c = D.datum.coroot a + D.datum.coroot b := by
    rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot, p₂,
      neg_one_smul, sub_neg_eq_add, add_comm]
  have hp' : 0 < D.datum.pairing i b := (C.pairing_eq_of_fixed hi h).symm ▸ hp
  have he : i = c := by
    apply eq_of_pairing
    · change 2 ≤ D.datum.root' i (D.datum.coroot c)
      rw [hc',map_add]
      exact add_le_add (show 1 ≤ D.datum.pairing i a from hp)
        (show 1 ≤ D.datum.pairing i b from hp')
    · rw [RootPairing.pairing_eq_add_of_root_eq_add hc]
      exact add_le_add (show 1 ≤ D.datum.pairing a i from pairing_pos_swap hp)
        (show 1 ≤ D.datum.pairing b i from pairing_pos_swap hp')
  have hs := (congrArg D.datum.root he).trans hc
  have hr := C.first_return h hs
  rw [minimalPeriod_eq_one_iff_isFixedPt.mpr hi,pow_one] at hr
  exact ⟨a,by rw [hr,hs]⟩

/-- A whole orbit of mutually orthogonal simple roots which pair positively
with a fixed root. -/
structure Descent (i : D.I) where
  pivot : D.I
  simple : pivot ∈ D.base.support
  pos : ∀ a ∈ C.orbit pivot, 0 < D.datum.pairing i a
  orthogonal : ∀ a ∈ C.orbit pivot, ∀ b ∈ C.orbit pivot, a ≠ b → D.datum.pairing a b = 0

theorem exists_descent {i : D.I} (hi : C.perm i = i) (hpos : D.base.IsPos i)
    (hne : ¬ C.Exchanged i) : Nonempty (C.Descent i) := by
  let := Fintype.ofFinite D.I
  obtain ⟨a,ha,hp⟩ := hpos.exists_mem_support_pos_pairingIn
  rw [pairingInt] at hp
  have hp' (b) (hb : b ∈ C.orbit a) : 0 < D.datum.pairing i b := by
    rw [C.pairing_eq_of_fixed hi (C.mem_orbit.mp hb)]
    exact pairing_pos_swap hp
  refine ⟨a, ha, hp', fun b hb c hc hbc => ?_⟩
  by_contra hn
  exact hne (C.exchanged_of_adjacent hi ((C.mem_orbit.mp hc).symm.trans (C.mem_orbit.mp hb))
    (hp' c hc) hbc.symm hn)

end Langlands.Endoscopy.Weighted.DiagramRootCycle
