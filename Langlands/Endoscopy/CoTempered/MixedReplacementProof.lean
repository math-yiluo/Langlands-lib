import Langlands.Endoscopy.CoTempered.MixedReplacement

/-! # The block calculation for case (c) of AGIKMS §7.6 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

universe w
namespace MixedReplacement

variable {W : Type w} [DecidableEq W] (R : MixedReplacement W)

private theorem removed_le (hc : R.φ.count (R.ρ, R.d) = R.k + 2)
    (ht : (R.ρ, R.t) ∈ R.φ) : R.removed ≤ R.φ := by
  apply Multiset.le_iff_count.mpr
  intro z
  rw [removed, Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton]
  by_cases h : (R.ρ, R.d) = z
  · subst z
    rw [ite_eq_left rfl, hc]
    split <;> omega
  · rw [ite_eq_right h, zero_add]
    split
    · next hz => rw [hz]; exact Multiset.one_le_count_iff_mem.mpr ht
    · exact Nat.zero_le _

private theorem survives (hc : R.φ.count (R.ρ, R.d) = R.k + 2)
    (j : ℕ) (hjt : j < R.t) (hj : (R.ρ, j) ∈ R.φ) :
    (R.ρ, j) ∈ R.φ - R.removed + R.lower := by
  apply Multiset.mem_add.mpr
  left
  rw [Multiset.mem_sub, removed, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_singleton, ite_eq_right (pair_ne hjt.ne), add_zero]
  split
  · next h => rw [← h, hc]; omega
  · exact Multiset.count_pos.mpr hj

private theorem base_eq (hpos : ∀ z ∈ R.φ - R.removed + R.lower, 0 < z.2) :
    natBlocks R.blocks.base = R.φ - R.removed + R.lower := by
  simp only [natBlocks, blocks, Multiset.map_map]
  refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id' _)
  intro z hz
  exact Prod.ext rfl (PNat.toPNat'_coe (hpos z hz))

/-- The equality of weights with both sides expressed as sums of natural numbers. -/
private theorem weight_eq (k d t r : ℕ) (hd : 2 ≤ d) (hdt : d ≤ t) (hp : d % 2 = t % 2) :
    (k + 1) * (r * d) + r * t =
      r * (d - 2 + 1) * 2 + 2 * (k + 1 + (t - d) / 2) * r + k * (r * (d - 2)) := by
  have ht : t = (d - 2 + 2) + 2 * ((t - d) / 2) := by omega
  conv_lhs =>
    rw [ht]
    lhs
    rw [← Nat.sub_add_cancel hd]
  ring

private theorem residual_degree (dim : W → ℕ) (hd : 2 ≤ R.d) (hdt : R.d ≤ R.t)
    (hp : R.d % 2 = R.t % 2)
    (hbal : natBlocks R.blocks.base + R.removed = R.φ + R.lower) :
    degree dim R.blocks.residual + R.dropDegree dim = R.originalDegree dim := by
  let wt := fun z : W × ℕ => dim z.1 * z.2
  have hlo : (R.lower.map wt).sum = R.k * (dim R.ρ * (R.d - 2)) := by
    unfold lower
    split
    · simp [wt]
    · simp [show R.d - 2 = 0 by omega]
  have h := congrArg (fun A => (Multiset.map wt A).sum) hbal
  simp only [removed, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.map_singleton, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_singleton, hlo] at h
  have he : degree dim R.blocks.residual = ((natBlocks R.blocks.base).map wt).sum +
      dim R.ρ * (R.d - 2 + 1) * 2 := by
    simp [degree, MixedBlocks.residual, natBlocks, wt, blocks, Function.comp_def]
  rw [he]
  change ((natBlocks R.blocks.base).map wt).sum +
      ((R.k + 1) * (dim R.ρ * R.d) + dim R.ρ * R.t) =
      R.originalDegree dim + R.k * (dim R.ρ * (R.d - 2)) at h
  rw [weight_eq _ _ _ _ hd hdt hp, ← add_assoc, ← add_assoc] at h
  exact Nat.add_right_cancel h

omit [DecidableEq W] in
private theorem swap_degree (dim : W → ℕ) (A : Blocks W) :
    degree dim (swap A) = degree dim A := by
  unfold degree swap
  rw [Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro z _
  exact mul_right_comm _ _ _

private theorem ambient_degree (dim : W → ℕ) :
    degree dim R.ambient = degree dim R.blocks.residual + 2 * dim R.gl.1 * R.gl.2.val := by
  simp [degree, ambient, plus, minus, R.glFixed]
  ring

private theorem residual_restricted (allowed : W → ℕ → Prop)
    (hb : ∀ z ∈ natBlocks R.blocks.base, R.dual z.1 = z.1 ∧ allowed z.1 (z.2 % 2))
    (hd : 2 ≤ R.d) (ha : allowed R.ρ (R.d % 2)) :
    Restricted R.dual allowed R.blocks.residual := by
  intro z hz
  rw [MixedBlocks.residual, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at hz
  rcases hz with ⟨u, hu, rfl⟩ | rfl
  · obtain ⟨hfix, htype⟩ := hb (u.1, u.2.val) (Multiset.mem_map.mpr ⟨u, hu, rfl⟩)
    exact ⟨hfix, by simpa using htype, Or.inl rfl⟩
  · refine ⟨R.fixed, ?_, Or.inr rfl⟩
    change allowed R.ρ ((R.d - 2 + 1 + 2 - 1) % 2)
    rwa [show R.d - 2 + 1 + 2 - 1 = R.d by omega]

private theorem ambient_restricted (allowed : W → ℕ → Prop)
    (hr : Restricted R.dual allowed R.blocks.residual)
    (ha : allowed R.gl.1 (R.gl.2.val % 2)) : Restricted R.dual allowed R.ambient := by
  intro z hz
  simp only [ambient, plus, minus, R.glFixed, Multiset.mem_add, Multiset.mem_singleton] at hz
  rcases hz with (rfl | hz) | rfl
  · exact ⟨R.glFixed, by simpa using ha, Or.inl rfl⟩
  · exact hr _ hz
  · exact ⟨R.glFixed, by simpa using ha, Or.inl rfl⟩

private theorem diagonal_eq (hd : 2 ≤ R.d) :
    natBlocks R.blocks.diagonal = natBlocks R.blocks.base + {(R.ρ, R.d)} +
      (if 2 < R.d then {(R.ρ, R.d - 2)} else 0) := by
  by_cases h : 2 < R.d
  · simp [MixedBlocks.diagonal, natBlocks, blocks, h, Nat.sub_pos_of_lt h, Nat.sub_add_cancel hd]
  · simp [MixedBlocks.diagonal, natBlocks, blocks, show R.d = 2 by omega]

private theorem correction_eq (hd : 2 ≤ R.d)
    (hbal : natBlocks R.blocks.base + R.removed = R.φ + R.lower)
    (hp : R.gl.1 = R.ρ → R.gl.2.val % 2 = R.d % 2) :
    correction (natBlocks (R.blocks.extend R.blocks.diagonal)) R.gl.1 R.gl.2.val =
      correction R.φ R.gl.1 R.gl.2.val := by
  have hext : natBlocks (R.blocks.extend R.blocks.diagonal) =
      natBlocks R.blocks.diagonal + Multiset.replicate 2 (R.gl.1, R.gl.2.val) := by
    simp only [MixedBlocks.extend, natBlocks, Multiset.map_add, Multiset.map_singleton,
      blocks, R.glFixed, Multiset.replicate_succ, Multiset.replicate_zero,
      ← Multiset.singleton_add, add_zero]
    ac_rfl
  rw [hext, correction_add_pair _ _ Iff.rfl]
  by_cases he : Even R.gl.2.val
  · simp [correction, he]
  have hcount : baseCount (natBlocks R.blocks.diagonal) R.gl.1 = baseCount R.φ R.gl.1 := by
    have hb := congrArg (fun A => baseCount A R.gl.1) hbal
    rw [R.diagonal_eq hd]
    by_cases h : R.gl.1 = R.ρ
    · have hgt : 2 < R.d := by
        have := hp h
        rw [Nat.even_iff] at he
        omega
      simp only [baseCount, removed, lower, ite_eq_left hgt, h, Multiset.map_add,
        Multiset.map_replicate, Multiset.map_singleton, Multiset.count_add,
        Multiset.count_replicate_self, Multiset.count_singleton_self] at hb ⊢
      change baseCount (natBlocks R.blocks.base) R.ρ + (R.k + 1 + 1) =
        baseCount R.φ R.ρ + R.k at hb
      change baseCount (natBlocks R.blocks.base) R.ρ + 1 + 1 = baseCount R.φ R.ρ
      omega
    · by_cases hgt : 2 < R.d <;>
        simpa [baseCount, removed, lower, hgt, Multiset.count_replicate,
          Multiset.count_singleton, h, Ne.symm h] using hb
  rw [correction, correction, hcount]

end MixedReplacement

open MixedReplacement

/-- The multiset replacement, positive degree drop, type and correction identities
for the mixed residual parameter in AGIKMS §7.6. -/
theorem mixedReplacement : MixedReplacementStatement.{w} := by
  intro W inst R dim allowed hφ hd hdt hp hc ht hdim
  have hle := R.removed_le hc ht
  have hρ := (hφ (R.ρ, R.d) (Multiset.count_pos.mp (by rw [hc]; omega))).2.2
  have hg : ∀ z ∈ R.φ - R.removed + R.lower,
      0 < z.2 ∧ R.dual z.1 = z.1 ∧ allowed z.1 (z.2 % 2) := by
    intro z hz
    rcases Multiset.mem_add.mp hz with hz | hz
    · exact hφ _ (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz)
    · unfold lower at hz
      split at hz
      · obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hz
        refine ⟨Nat.sub_pos_of_lt (by assumption), R.fixed, ?_⟩
        change allowed R.ρ ((R.d - 2) % 2)
        rwa [show (R.d - 2) % 2 = R.d % 2 by omega]
      · exact absurd hz (Multiset.notMem_zero _)
  have hb := R.base_eq (fun z hz => (hg z hz).1)
  have hbal : natBlocks R.blocks.base + R.removed = R.φ + R.lower := by
    rw [hb, add_right_comm, Multiset.sub_add_cancel hle]
  have hdeg := R.residual_degree dim hd hdt hp hbal
  have hr := R.residual_restricted allowed (fun z hz => (hg z (hb ▸ hz)).2) hd hρ
  refine ⟨hle, hbal, ?_, ?_, hdeg, swap_degree dim _, ?_, hr,
    R.ambient_restricted allowed hr, R.correction_eq hd hbal⟩
  · intro j _ hjt hj
    rw [hb]
    exact R.survives hc j hjt hj
  · unfold dropDegree
    positivity
  · rw [R.ambient_degree, add_right_comm, hdeg]

end Langlands.Endoscopy.CoTempered
