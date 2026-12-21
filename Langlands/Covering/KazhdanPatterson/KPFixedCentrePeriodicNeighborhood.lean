import Langlands.Covering.KazhdanPatterson.KPFixedCentreCosetPeriod
import Langlands.TraceFormula.RestrictedTensor.LocalOperator

/-! # Small periodic cosets and return by coprime powers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson
open scoped _root_.Topology

variable {G : Type*} [Group G] [TopologicalSpace G] {g : G}

/-- The nonnegative powers of an element admit representatives in one compact set
modulo the centre. -/
def IsKPCompactModuloCentre (g : G) : Prop :=
  ∃ s : Set G, IsCompact s ∧ ∀ i : ℕ, ∃ w ∈ s, ∃ z : Subgroup.center G, g ^ i = w * z.val

namespace IsKPCompactModuloCentre
variable [IsTopologicalGroup G]

theorem recurrence (hg : IsKPCompactModuloCentre g) (U : OpenSubgroup G) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : Subgroup.center G, ∃ x ∈ U, g ^ m = z.val * x := by
  obtain ⟨s,hs,hrep⟩ := hg
  choose w hw z hz using hrep
  let f : G → G ⧸ U.toSubgroup := QuotientGroup.mk
  have hf : (f '' s).Finite := (hs.image QuotientGroup.continuous_mk).finite_of_discrete
  obtain ⟨i,_,j,_,hne,he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (t := f '' s) (f := fun i : ℕ => f (w i)) (fun i _ => ⟨w i,hw i,rfl⟩) hf
  obtain ⟨a,b,hab,he⟩ : ∃ a b : ℕ, a < b ∧ f (w a) = f (w b) := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨i,j,hl,he⟩
    · exact ⟨j,i,hl,he.symm⟩
  refine ⟨b-a, Nat.sub_pos_of_lt hab, (z a)⁻¹ * z b, (w a)⁻¹ * w b,
    QuotientGroup.eq.mp he, ?_⟩
  change g ^ (b-a) = ((z a).val⁻¹ * (z b).val) * _
  have hpow : g ^ (b-a) = (g ^ a)⁻¹ * g ^ b := by
    rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.add_sub_of_le hab.le]
  rw [hpow,hz a,hz b,mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (w a)⁻¹,
    Subgroup.mem_center_iff.mp (z b).property]

private theorem stable_subgroup (U : OpenSubgroup G) (m : ℕ) (hm : 0 < m)
    (z : Subgroup.center G) (x : G) (hx : x ∈ U) (he : g ^ m = z.val * x) :
    ∃ K : OpenSubgroup G, K ≤ U ∧ x ∈ K ∧ ∀ y ∈ K, g⁻¹ * y * g ∈ K := by
  let V : Subgroup G := {
    carrier := {y | ∀ i : Fin m, (g ^ i.val)⁻¹ * y * g ^ i.val ∈ U}
    one_mem' := by intro i; simp
    mul_mem' := by
      intro a b ha hb i
      convert U.mul_mem (ha i) (hb i) using 1
      group
      rfl
    inv_mem' := by
      intro a ha i
      simpa [mul_assoc] using U.inv_mem (ha i) }
  let K : OpenSubgroup G := ⟨V, by
    change IsOpen {y | ∀ i : Fin m, (g ^ i.val)⁻¹ * y * g ^ i.val ∈ U}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => U.isOpen.preimage
      (show Continuous (fun y => (g ^ i.val)⁻¹ * y * g ^ i.val) by fun_prop)⟩
  have hsub : K ≤ U := by
    intro y hy
    simpa using hy (⟨0,hm⟩ : Fin m)
  refine ⟨K,hsub,?_,?_⟩
  · intro i
    have hcomm : Commute (g ^ i.val) x := by
      have hzx : x = z.val⁻¹ * g ^ m := by rw [he,inv_mul_cancel_left]
      rw [hzx]
      exact (show Commute (g ^ i.val) z.val from Subgroup.mem_center_iff.mp z.property _).inv_right.mul_right
        (Commute.pow_pow_self g i.val m)
    rwa [mul_assoc, ← hcomm.eq, inv_mul_cancel_left]
  · intro y hy i
    have hconj : (g ^ (i.val+1))⁻¹ * y * g ^ (i.val+1) ∈ U := by
      by_cases hi : i.val+1 < m
      · exact hy ⟨_,hi⟩
      rw [show i.val+1 = m by omega,he,mul_inv_rev,mul_assoc, mul_assoc,
        ← mul_assoc y, Subgroup.mem_center_iff.mp z.property y, mul_assoc z.val,
        inv_mul_cancel_left]
      exact U.mul_mem (U.inv_mem hx) (U.mul_mem (hsub hy) hx)
    rw [pow_succ',mul_inv_rev] at hconj
    simpa only [mul_assoc] using hconj

/-- A period can be chosen divisible by the prescribed degree and with
central multiplier itself a power of that degree. -/
theorem neighborhood [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (hg : IsKPCompactModuloCentre g) {O : Set G} (hO : O ∈ 𝓝 g) {d : ℕ} (hd : 0 < d) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (∀ u ∈ K, g * u ∈ O) ∧
      ∃ n : ℕ, 1 < n ∧ d ∣ n ∧ ∃ z : Subgroup.center G, HasKPCosetPeriod K g (z.val ^ d) n := by
  have hU : (fun u => g * u) ⁻¹' O ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hO)
  obtain ⟨U,hc,hU'⟩ := TraceFormula.RestrictedTensor.exists_compact_openSubgroup_subset hU
  obtain ⟨m,hm,z,x,hx,he⟩ := hg.recurrence U
  obtain ⟨K,hKU,hxK,hstable⟩ := stable_subgroup U m hm z x hx he
  have hcomm : Commute z.val x := (Subgroup.mem_center_iff.mp z.property x).symm
  refine ⟨K,hc.of_isClosed_subset K.isClosed hKU,fun u hu => hU' (hKU hu),
    m * 2 * d, ?_,dvd_mul_left _ _,z ^ 2,hstable,(x ^ 2) ^ d, K.pow_mem (K.pow_mem hxK 2) d,?_⟩
  · have := Nat.mul_le_mul_left (m*2) hd
    omega
  · change g ^ (m * 2 * d) = (z.val ^ 2) ^ d * _
    rw [pow_mul,pow_mul,he,hcomm.mul_pow,((hcomm.pow_left 2).pow_right 2).mul_pow]

end IsKPCompactModuloCentre

namespace HasKPCosetPeriod
variable {K : OpenSubgroup G} {z : G} {n : ℕ} (h : HasKPCosetPeriod K g z n)
include h

private theorem conj_pow_mem (k : ℕ) {u : G} (hu : u ∈ K) :
    (g ^ k)⁻¹ * u * g ^ k ∈ K := by
  induction k with
  | zero => simpa using hu
  | succ k ih => simpa only [pow_succ,mul_inv_rev,mul_assoc] using h.1 _ ih

private theorem pow_coset (k l : ℕ) {u : G} (hu : u ∈ K) :
    ∃ v ∈ K, (g ^ k * u) ^ l = g ^ (k*l) * v := by
  induction l with
  | zero => exact ⟨1,K.one_mem,by simp⟩
  | succ l ih =>
    obtain ⟨v,hv,he⟩ := ih
    refine ⟨_,K.mul_mem (h.conj_pow_mem k hv) hu,?_⟩
    rw [pow_succ,he,Nat.mul_succ,pow_add]
    group

/-- Every point of a coset indexed by a unit modulo the period has a positive
power in a central translate of the original coset. -/
theorem return_pow (hz : z ∈ Subgroup.center G) (hn : 1 < n) {k : ℕ} (hk : k.Coprime n)
    {u : G} (hu : u ∈ K) :
    ∃ l q : ℕ, k*l = 1 + n*q ∧ ∃ v ∈ K, (g ^ k * u) ^ l = z ^ q * (g * v) := by
  obtain ⟨l,_,hl⟩ := Nat.exists_mul_mod_eq_one_of_coprime hk hn
  let q := k*l/n
  have he : k*l = 1 + n*q := by
    simpa only [hl] using (Nat.mod_add_div (k*l) n).symm
  obtain ⟨v,hv,hev⟩ := h.pow_coset k l hu
  obtain ⟨x,hx,hxg⟩ := h.2
  have hc : Commute z x := (Subgroup.mem_center_iff.mp hz x).symm
  have hg : Commute g z := Subgroup.mem_center_iff.mp hz g
  refine ⟨l,q,he,x ^ q * v,K.mul_mem (K.pow_mem hx q) hv,?_⟩
  rw [hev,he,pow_add,pow_one,pow_mul,hxg,hc.mul_pow, ← mul_assoc g,
    (hg.pow_right q).eq]
  simp only [mul_assoc]

end HasKPCosetPeriod
end Langlands.KazhdanPatterson
