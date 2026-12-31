import Langlands.Cohomology.DivisibleSystem.ProPInvariants
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.GroupTheory.Sylow

/-! Two consequences of the finite quotient criterion for pro-p groups. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands.Cohomology Filter Topology

def PowerLimit {P : Type*} [Group P] [TopologicalSpace P] (p : ℕ) (a : P) : Prop :=
  Tendsto (fun n : ℕ => a ^ p ^ n) atTop (𝓝 1)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} {p : ℕ}

theorem proP_limit (h : IsProPSubgroup p H) (x : H) : PowerLimit p x := by
  let _ := h.compactSpace
  let _ := h.totallyDisconnectedSpace
  apply tendsto_nhds.mpr
  intro U ho hu
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho hu
  obtain ⟨n,hn⟩ := h.isPGroup N (QuotientGroup.mk x)
  rw [← QuotientGroup.mk_pow] at hn
  have mem := (QuotientGroup.eq_one_iff _).mp hn
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  change x ^ p ^ (n + k) ∈ U
  rw [pow_add,pow_mul]
  exact sub (N.toSubgroup.pow_mem mem _)

theorem proP_open_index (h : IsProPSubgroup p H) (L : Subgroup H)
    (ho : IsOpen (L : Set H)) (hc : ¬ p ∣ L.index) : L = ⊤ := by
  let _ := h.compactSpace
  let _ := h.totallyDisconnectedSpace
  have : Fact p.Prime := ⟨h.prime⟩
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho L.one_mem
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp (h.isPGroup N)
  have dvd : L.index ∣ p ^ n := by
    rw [← hn,← Subgroup.index_eq_card]
    exact Subgroup.index_dvd_of_le (show N.toSubgroup ≤ L from sub)
  exact Subgroup.index_eq_one.mp (Nat.eq_one_of_dvd_coprimes
    ((h.prime.coprime_iff_not_dvd.mpr hc).pow_left n) dvd dvd_rfl)

variable {P Q : Type*} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]

theorem PowerLimit.map {a : P} (ha : PowerLimit p a) (f : P →* Q)
    (hf : Continuous f) : PowerLimit p (f a) := by
  simpa only [PowerLimit,Function.comp_def,map_pow,map_one] using (hf.tendsto 1).comp ha

omit [TopologicalSpace P] in
theorem coprime_order {a : P} {n d : ℕ} (h : Nat.Coprime p d)
    (hp : a ^ p ^ n = 1) (hd : a ^ d = 1) : a = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (h.pow_left n)
    (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_of_pow_eq_one hd))

end CuspidalInduction.Cover
