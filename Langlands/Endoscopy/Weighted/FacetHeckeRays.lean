import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.LatticeQuotientVolumeBound

/-! # Opposite rays of compact subgroups with multiplicative indices -/

namespace Langlands.Endoscopy.Weighted.Facet.HeckeRays

open Subgroup

variable {G : Type*} [Group G] {A B C : Subgroup G}

/-- Equality in the index bound forces every coset in the middle group to
have a representative in its intersection with the first group. -/
theorem middle_index (hb : B.relIndex A ≠ 0) (hc : C.relIndex B ≠ 0)
    (hm : C.relIndex A = C.relIndex B * B.relIndex A) :
    C.relIndex (B ⊓ A) = C.relIndex B := by
  have hca : C.relIndex A ≠ 0 := by
    rw [hm]
    exact mul_ne_zero hc hb
  refine le_antisymm (relIndex_le_of_le_right inf_le_left hc) ?_
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_ne_zero hb)
  rw [← hm, relIndex_inf_mul_relIndex]
  exact relIndex_le_of_le_left inf_le_left (relIndex_inf_ne_zero hca hb)

/-- Every element fixing both ends also fixes the middle. -/
theorem ends_le_middle (hb : B.relIndex A ≠ 0) (hc : C.relIndex B ≠ 0)
    (hm : C.relIndex A = C.relIndex B * B.relIndex A) : C ⊓ A ≤ B := by
  have hca : C.relIndex A ≠ 0 := by
    rw [hm]
    exact mul_ne_zero hc hb
  apply relIndex_eq_one.mp
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hca)
  rw [relIndex_inf_mul_relIndex, inf_comm B C, ← relIndex_inf_mul_relIndex,
    middle_index hb hc hm, one_mul, ← hm]

/-- The two end stabilizers inside the middle group multiply onto it. -/
theorem factor_middle (hb : B.relIndex A ≠ 0) (hc : C.relIndex B ≠ 0)
    (hm : C.relIndex A = C.relIndex B * B.relIndex A) {g : G} (hg : g ∈ B) :
    ∃ a ∈ B ⊓ A, a⁻¹ * g ∈ C := by
  let f := quotientSubgroupOfEmbeddingOfLE C (show B ⊓ A ≤ B from inf_le_left)
  have : Finite (B ⧸ C.subgroupOf B) := Nat.finite_of_card_ne_zero hc
  have hf : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨f.injective, middle_index hb hc hm⟩).2
  obtain ⟨q, hq⟩ := hf (QuotientGroup.mk (⟨g, hg⟩ : B))
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  change QuotientGroup.mk (s := C.subgroupOf B) (⟨a.val, a.property.1⟩ : B) =
    QuotientGroup.mk (⟨g, hg⟩ : B) at hq
  exact ⟨a.val, a.property, (QuotientGroup.eq (s := C.subgroupOf B) (a := (⟨a.val, a.property.1⟩ : B))
    (b := (⟨g, hg⟩ : B))).mp hq⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Suppose relative indices multiply along the line of closed subgroups `H n`.
At the compact middle group one can factor simultaneously at all distances. -/
theorem factor (H : ℤ → Subgroup G) (h₀ : IsCompact (H 0 : Set G))
    (hc : ∀ n, IsClosed (H n : Set G))
    (hf : ∀ i j, i ≤ j → (H j).relIndex (H i) ≠ 0)
    (hm : ∀ i j k, i ≤ j → j ≤ k → (H k).relIndex (H i) =
      (H k).relIndex (H j) * (H j).relIndex (H i))
    {g : G} (hg : g ∈ H 0) :
    ∃ a b : G, (∀ n : ℕ, a ∈ H (-(n : ℤ))) ∧ (∀ n : ℕ, b ∈ H n) ∧ g = a * b := by
  have hle (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) : H k ⊓ H i ≤ H j :=
    ends_le_middle (hf _ _ hij) (hf _ _ hjk) (hm _ _ _ hij hjk)
  let S (n : ℕ) : Set G := {a | a ∈ H 0 ∧ a ∈ H (-(n : ℤ)) ∧ a⁻¹ * g ∈ H n}
  have hclosed (n : ℕ) : IsClosed (S n) :=
    (hc 0).inter ((hc _).inter ((hc _).preimage (continuous_inv.mul continuous_const)))
  have hstep (n : ℕ) : S (n + 1) ⊆ S n := by
    rintro a ⟨ha, hl, hr⟩
    exact ⟨ha, hle (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) 0 (by omega) (by omega) ⟨ha, hl⟩,
      hle 0 n (n + 1 : ℕ) (by omega) (by omega) ⟨hr, (H 0).mul_mem ((H 0).inv_mem ha) hg⟩⟩
  have hnonempty (n : ℕ) : (S n).Nonempty := by
    have hl : -(n : ℤ) ≤ 0 := by omega
    have hr : (0 : ℤ) ≤ n := by omega
    obtain ⟨a, ⟨ha, ha'⟩, hx⟩ := factor_middle (hf _ _ hl) (hf _ _ hr) (hm _ _ _ hl hr) hg
    exact ⟨a, ha, ha', hx⟩
  have hs₀ := h₀.of_isClosed_subset (hclosed 0) (fun _ ha => ha.1)
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    hstep hnonempty hs₀ hclosed
  exact ⟨a, a⁻¹ * g, fun n => (Set.mem_iInter.mp ha n).2.1,
    fun n => (Set.mem_iInter.mp ha n).2.2, (mul_inv_cancel_left a g).symm⟩

/-- A compact open subgroup splits along the opposite rays of `x` when the
indices of the conjugate intersections multiply on nonnegative powers. -/
theorem factor_conj (I : Subgroup G) (ho : IsOpen (I : Set G)) (hk : IsCompact (I : Set G))
    (x : G)
    (hm : ∀ m n : ℕ, (I.map (MulAut.conj (x ^ (m + n))).toMonoidHom).relIndex I =
      (I.map (MulAut.conj (x ^ n)).toMonoidHom).relIndex I *
      (I.map (MulAut.conj (x ^ m)).toMonoidHom).relIndex I)
    {g : G} (hg : g ∈ I) :
    ∃ a b : G, (∀ n : ℕ, x ^ n * a * (x ^ n)⁻¹ ∈ I) ∧
      (∀ n : ℕ, (x ^ n)⁻¹ * b * x ^ n ∈ I) ∧ g = a * b := by
  let H (i : ℤ) := I.map (MulAut.conj (x ^ i)).toMonoidHom
  have hmem (i : ℤ) (y : G) : y ∈ H i ↔ (x ^ i)⁻¹ * y * x ^ i ∈ I := by
    unfold H
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  have hzero : H 0 = I := by
    ext y
    simp [hmem]
  have hpre (i : ℤ) : (H i : Set G) = (fun y : G => (x ^ i)⁻¹ * y * x ^ i) ⁻¹' (I : Set G) :=
    Set.ext (hmem i)
  have hopen (i : ℤ) : IsOpen (H i : Set G) := by
    rw [hpre]
    exact ho.preimage (by fun_prop)
  have hshift (i j : ℤ) : H (i + j) = (H j).map (MulAut.conj (x ^ i)).toMonoidHom := by
    ext y
    rw [hmem, Subgroup.mem_map_equiv, MulAut.conj_symm_apply, hmem, zpow_add, mul_inv_rev]
    simp only [mul_assoc]
  have hi (i j : ℤ) (hij : i ≤ j) :
      (H j).relIndex (H i) = (H (↑(j - i).toNat)).relIndex I := by
    have he : H j = (H (↑(j - i).toNat)).map (MulAut.conj (x ^ i)).toMonoidHom := by
      rw [← hshift]
      congr 1
      omega
    have hb : H i = I.map (MulAut.conj (x ^ i)).toMonoidHom := rfl
    rw [he, hb]
    exact Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj (x ^ i)).injective
  have hfin (i j : ℤ) (hij : i ≤ j) : (H j).relIndex (H i) ≠ 0 := by
    rw [hi i j hij]
    exact HarishChandraSchwartz.relIndex_ne_zero_of_open_compact _ (hopen _) _ hk
  have hmul (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) :
      (H k).relIndex (H i) = (H k).relIndex (H j) * (H j).relIndex (H i) := by
    rw [hi i k (hij.trans hjk), hi j k hjk, hi i j hij,
      show (k - i).toNat = (j - i).toNat + (k - j).toNat by omega]
    simpa only [H, zpow_natCast] using hm (j - i).toNat (k - j).toNat
  obtain ⟨a, b, ha, hb, hab⟩ := factor H (by rwa [hzero])
    (fun i => (H i).isClosed_of_isOpen (hopen i)) hfin hmul (g := g) (by rwa [hzero])
  exact ⟨a, b, fun n => by simpa [hmem] using ha n,
    fun n => by simpa [hmem] using hb n, hab⟩

/-- If consecutive forward conjugates of the first factor agree modulo a
closed subgroup, compactness moves that factor onto the other ray modulo
this subgroup. -/
theorem move_to_ray (I A : Subgroup G) (hk : IsCompact (I : Set G))
    (hc : IsClosed (I : Set G)) (ha : IsClosed (A : Set G))
    (x : G) (hstep : ∀ a ∈ I, x * a * x⁻¹ ∈ I → x ^ 2 * a * (x ^ 2)⁻¹ ∈ I →
      (x * a * x⁻¹) * a⁻¹ ∈ A)
    {g : G} (hg : ∃ a b : G, (∀ n : ℕ, x ^ n * a * (x ^ n)⁻¹ ∈ I) ∧
      (∀ n : ℕ, (x ^ n)⁻¹ * b * x ^ n ∈ I) ∧ g = a * b) :
    ∃ k ∈ A, ∃ y : G, (∀ n : ℕ, (x ^ n)⁻¹ * y * x ^ n ∈ I) ∧ g = k * y := by
  obtain ⟨a, b, ha', hb, rfl⟩ := hg
  let z (n : ℕ) := x ^ n * a * (x ^ n)⁻¹
  have hz (n : ℕ) : z n ∈ I := ha' n
  have hplus (n m : ℕ) : z (m + n) = x ^ m * z n * (x ^ m)⁻¹ := by
    simp only [z, pow_add, mul_inv_rev, mul_assoc]
  have hcong (n : ℕ) : z n * a⁻¹ ∈ A := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have h₁ := hz (1 + n)
      have h₂ := hz (2 + n)
      rw [hplus, pow_one] at h₁
      rw [hplus] at h₂
      have h := A.mul_mem (hstep _ (hz n) h₁ h₂) ih
      rw [mul_assoc, inv_mul_cancel_left] at h
      rwa [add_comm, hplus, pow_one]
  let S (n : ℕ) : Set G := {u | u ∈ I ∧ u * a⁻¹ ∈ A ∧
    ∀ m : ℕ, m ≤ n → (x ^ m)⁻¹ * u * x ^ m ∈ I}
  have hclosed (n : ℕ) : IsClosed (S n) := by
    have hlast : IsClosed {u : G | ∀ m : ℕ, m ≤ n → (x ^ m)⁻¹ * u * x ^ m ∈ I} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun m => isClosed_iInter fun _ =>
        hc.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    exact hc.inter ((ha.preimage (continuous_id.mul continuous_const)).inter hlast)
  have hn (n : ℕ) : (S n).Nonempty := by
    refine ⟨z n, hz n, hcong n, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hplus]
    simpa [mul_assoc] using hz k
  have hdec (n : ℕ) : S (n + 1) ⊆ S n :=
    fun _ h => ⟨h.1, h.2.1, fun m hm => h.2.2 m (Nat.le_succ_of_le hm)⟩
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hdec hn (hk.of_isClosed_subset (hclosed 0) (fun _ h => h.1)) hclosed
  have hu' := Set.mem_iInter.mp hu
  refine ⟨(u * a⁻¹)⁻¹, A.inv_mem (hu' 0).2.1, u * b, fun n => ?_, ?_⟩
  · simpa [mul_assoc] using I.mul_mem ((hu' n).2.2 n le_rfl) (hb n)
  · simp [mul_assoc]

end Langlands.Endoscopy.Weighted.Facet.HeckeRays
