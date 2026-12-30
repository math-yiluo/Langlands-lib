import Langlands.Endoscopy.Weighted.DiagramRootCycle

/-! # The first return on a doubled restriction exchanges the summands -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramRootCycle
open Nonstandard Function
open scoped Classical

variable {D : BasedDatum.{0,0,0}} (C : DiagramRootCycle D)

/-- The based automorphism iterated `k` times. -/
def power (k : ℕ) : DiagramRootCycle D where
  θ := C.θ ^ k
  based i := by
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ']
      exact ih.trans (C.based _)

theorem power_perm (k : ℕ) : (C.power k).perm = C.perm ^ k :=
  map_pow (RootPairing.Equiv.indexHom D.datum) C.θ k

theorem power_sum {i a b : D.I} (h : D.datum.root i = D.datum.root a + D.datum.root b)
    (k : ℕ) : D.datum.root ((C.perm ^ k) i) =
      D.datum.root ((C.perm ^ k) a) + D.datum.root ((C.perm ^ k) b) := by
  rw [← C.power_perm]
  simp only [perm, ← (C.power k).θ.toHom.root_weightMap_apply, h, map_add]

theorem pairing_nonpos {a c : D.I} (h : C.perm.SameCycle a c) (hne : c ≠ a) :
    D.datum.pairing c a ≤ 0 := by
  let := Fintype.ofFinite D.I
  by_contra! hp
  rw [← D.datum.algebraMap_pairingIn ℤ] at hp
  obtain ⟨d,hd⟩ := D.datum.root_sub_root_mem_of_pairingIn_pos
    (show 0 < D.datum.pairingIn ℤ c a from hp) hne
  obtain ⟨x,hx,hreg⟩ := C.regular
  apply hreg d
  change D.datum.toLinearMap (D.datum.root d) x = 0
  rw [hd,map_sub,LinearMap.sub_apply]
  exact sub_eq_zero.mpr (C.restrict_eq h hx)

theorem pairing_ge {a c : D.I} (h : C.perm.SameCycle a c) (hne : c ≠ a) :
    -1 ≤ D.datum.pairing c a := by
  have hp := C.column_pos a
  have hc := Finset.mem_erase.mpr ⟨hne,C.mem_orbit.mpr h⟩
  rw [← Finset.add_sum_erase _ _ (C.self_mem a), ← Finset.add_sum_erase _ _ hc,
    D.datum.pairing_same] at hp
  have hn : ∑ d ∈ ((C.orbit a).erase a).erase c, D.datum.pairing d a ≤ 0 := by
    refine Finset.sum_nonpos fun d hd => ?_
    obtain ⟨hd',hd''⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)
    exact C.pairing_nonpos (C.mem_orbit.mp hd'') hd'
  omega

theorem neighbour_unique {a c d : D.I} (hc : C.perm.SameCycle a c)
    (hd : C.perm.SameCycle a d) (pc : D.datum.pairing c a = -1)
    (pd : D.datum.pairing d a = -1) : c = d := by
  by_contra h
  have hca : c ≠ a := by intro e; rw [e, D.datum.pairing_same] at pc; contradiction
  have hda : d ≠ a := by intro e; rw [e, D.datum.pairing_same] at pd; contradiction
  have hp := C.column_pos a
  have hc' := Finset.mem_erase.mpr ⟨hca, C.mem_orbit.mpr hc⟩
  have hd' := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_erase.mpr ⟨hda, C.mem_orbit.mpr hd⟩⟩
  rw [← Finset.add_sum_erase _ _ (C.self_mem a), ← Finset.add_sum_erase _ _ hc',
    ← Finset.add_sum_erase _ _ hd', D.datum.pairing_same, pc, pd] at hp
  have hn : ∑ x ∈ (((C.orbit a).erase a).erase c).erase d, D.datum.pairing x a ≤ 0 := by
    refine Finset.sum_nonpos fun x hx => ?_
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    exact C.pairing_nonpos (C.mem_orbit.mp h₂) h₁
  omega

theorem pairing_of_sum {a b i : D.I} (h : C.perm.SameCycle a b)
    (hs : D.datum.root i = D.datum.root a + D.datum.root b) : D.datum.pairing b a = -1 := by
  have hne : b ≠ a := by
    intro he
    subst b
    have : HasUniqueDiv D.X := .of_isTorsionFree ℤ D.X
    exact D.datum.nsmul_notMem_range_root (i := a) (n := 2) ⟨i,by rw [two_smul,hs]⟩
  have hn : D.datum.pairing b a ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hreg⟩ := C.regular
    apply hreg (D.datum.reflectionPerm a i)
    change D.datum.toLinearMap (D.datum.root _) x = 0
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root,
      RootPairing.pairing_eq_add_of_root_eq_add hs, hz, add_zero, D.datum.pairing_same, hs,
      two_smul, add_sub_add_left_eq_sub, map_sub, LinearMap.sub_apply]
    exact sub_eq_zero.mpr (C.restrict_eq h hx)
  have := C.pairing_ge h hne
  have := C.pairing_nonpos h hne
  omega

theorem swap_of_power {a b : D.I} (h : C.perm.SameCycle a b)
    (h₁ : D.datum.pairing b a = -1) (h₂ : D.datum.pairing a b = -1)
    {k : ℕ} (hk : (C.perm ^ k) a = b) : (C.perm ^ k) b = a := by
  have hp : D.datum.pairing ((C.perm ^ k) b) ((C.perm ^ k) a) = D.datum.pairing b a := by
    rw [← C.power_perm]
    exact (C.power k).θ.toHom.pairing
  rw [hk,h₁] at hp
  exact C.neighbour_unique (Equiv.Perm.sameCycle_pow_right.mpr .rfl) h.symm hp h₂

/-- If two roots in the same cycle sum to a root, the least positive power
fixing the sum exchanges them. -/
theorem first_return {a b i : D.I} (h : C.perm.SameCycle a b)
    (hs : D.datum.root i = D.datum.root a + D.datum.root b) :
    (C.perm ^ minimalPeriod C.perm i) a = b := by
  have h₁ := C.pairing_of_sum h hs
  have h₂ := C.pairing_of_sum h.symm (hs.trans (add_comm _ _))
  let d := minimalPeriod C.perm i
  have hi : (C.perm ^ d) i = i := (isPeriodicPt_minimalPeriod C.perm i).eq
  have hne : (C.perm ^ d) a ≠ a := by
    intro ha
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    have hk' := C.swap_of_power h h₁ h₂ hk
    have hki : IsPeriodicPt C.perm k i := by
      change (C.perm ^ k) i = i
      apply D.datum.root.injective
      rw [C.power_sum hs, hk, hk', hs, add_comm]
    have hak : IsPeriodicPt C.perm k a :=
      (show IsPeriodicPt C.perm d a from ha).trans_dvd hki.minimalPeriod_dvd
    have hab : b = a := hk.symm.trans hak.eq
    rw [hab, D.datum.pairing_same] at h₁
    contradiction
  by_contra hne'
  let c := (C.perm ^ d) a
  have hac : C.perm.SameCycle a c := Equiv.Perm.sameCycle_pow_right.mpr .rfl
  have p₁ := C.pairing_nonpos hac.symm (Ne.symm hne)
  have p₂ := C.pairing_nonpos (hac.symm.trans h) (Ne.symm hne')
  have hpc : D.datum.pairing i c = D.datum.pairing i a := by
    change D.datum.pairing i ((C.perm ^ d) a) = _
    conv_lhs => lhs; rw [← hi]
    rw [← C.power_perm]
    exact (C.power d).θ.toHom.pairing
  rw [RootPairing.pairing_eq_add_of_root_eq_add hs, RootPairing.pairing_eq_add_of_root_eq_add hs,
    D.datum.pairing_same, h₁] at hpc
  change D.datum.pairing b c ≤ 0 at p₂
  omega

/-- A root that restricts to twice the restriction of another root. -/
def Double (i : D.I) : Prop :=
  ∃ a, ∀ x, C.Fixed x → D.datum.root' i x = 2 * D.datum.root' a x

/-- A sum of a root and its next translate. For a fixed sum, the
automorphism necessarily swaps the two summands. -/
def Exchanged (i : D.I) : Prop :=
  ∃ a, D.datum.root i = D.datum.root a + D.datum.root (C.perm a)

theorem double_of_exchanged {k : ℕ} {i : D.I} (hs : (C.power k).Exchanged i) :
    C.Double i := by
  obtain ⟨a,ha⟩ := hs
  rw [power_perm] at ha
  refine ⟨a, fun x hx => ?_⟩
  change D.datum.toLinearMap (D.datum.root i) x = _
  rw [ha,map_add,LinearMap.add_apply]
  change D.datum.root' a x + D.datum.root' _ x = _
  rw [C.restrict_eq (Equiv.Perm.sameCycle_pow_right.mpr .rfl) hx, two_mul]

theorem not_double_of_sum {a b i : D.I} (h : C.perm.SameCycle a b)
    (hs : D.datum.root i = D.datum.root a + D.datum.root b) : ¬ C.Double a := by
  have hp := C.pairing_of_sum h.symm (hs.trans (add_comm _ _))
  have hba : b ≠ a := by intro e; rw [e, D.datum.pairing_same] at hp; contradiction
  have hle : D.datum.root' a (C.corootSum a) ≤ 1 := by
    rw [corootSum, map_sum]
    change ∑ c ∈ C.orbit a, D.datum.pairing a c ≤ 1
    have hb := Finset.mem_erase.mpr ⟨hba,C.mem_orbit.mpr h⟩
    rw [← Finset.add_sum_erase _ _ (C.self_mem a), ← Finset.add_sum_erase _ _ hb,
      D.datum.pairing_same, hp]
    have hn : ∑ c ∈ ((C.orbit a).erase a).erase b, D.datum.pairing a c ≤ 0 := by
      refine Finset.sum_nonpos fun c hc => ?_
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)
      exact C.pairing_nonpos (C.mem_orbit.mp hm).symm hne.symm
    omega
  rintro ⟨j,hj⟩
  have := hj _ (C.corootSum_fixed a)
  have := C.corootSum_pos a
  omega

theorem double_iff (i : D.I) :
    C.Double i ↔ (C.power (minimalPeriod C.perm i)).Exchanged i := by
  let := Fintype.ofFinite D.I
  refine ⟨?_, C.double_of_exchanged⟩
  unfold Exchanged
  rw [power_perm]
  rintro ⟨j,he⟩
  obtain ⟨a,ha,hp⟩ := C.positive_pair (by decide : (0 : ℤ) < 2) he
  have hia : i ≠ a := by
    obtain ⟨x,hx,hreg⟩ := C.regular
    intro e
    have ht := he x hx
    rw [e, C.restrict_eq (C.mem_orbit.mp ha) hx] at ht
    exact hreg j (by omega)
  obtain ⟨b,hb⟩ := D.datum.root_sub_root_mem_of_pairingIn_pos hp hia
  have hs : D.datum.root i = D.datum.root a + D.datum.root b := by rw [hb]; abel
  have h : C.perm.SameCycle a b := by
    refine C.sameCycle_iff.mpr fun x hx => ?_
    change D.datum.toLinearMap (D.datum.root b) x = _
    rw [hb,map_sub,LinearMap.sub_apply]
    change D.datum.root' i x - D.datum.root' a x = _
    rw [he x hx, C.restrict_eq (C.mem_orbit.mp ha) hx]
    omega
  exact ⟨a, by rw [C.first_return h hs, hs]⟩

end Langlands.Endoscopy.Weighted.DiagramRootCycle
