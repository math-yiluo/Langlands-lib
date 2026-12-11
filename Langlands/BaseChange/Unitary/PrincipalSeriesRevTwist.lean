import Langlands.BaseChange.Unitary.PrincipalSeriesBlockEmbedding

/-!
# The conjugate inverse transpose about the antidiagonal

For a ring automorphism `c` of `R`, `revTwist c` is the automorphism `X ↦ J c(X)⁻ᵀ J⁻¹` of
`GL_n(R)`, where `J` is the antidiagonal permutation matrix; its entries are
`(revTwist c X)ᵢⱼ = c((X⁻¹)_{j̄ ī})` with `ī` the reversed coordinate. It is the twist whose
fixed points form the unitary group of the antidiagonal Hermitian form. The module records
that it is an involution when `c` is, that it preserves upper and lower unipotent, diagonal and
integral matrices, and that it is continuous, and how it moves block embeddings: on blocks
placed at coordinates `ι` it is the twist of the block placed at the mirrored coordinates.
Block embeddings at disjoint coordinates commute.
-/

set_option autoImplicit false

open Matrix

namespace Langlands.GeneralLinear

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The conjugate inverse transpose about the antidiagonal. -/
def revTwist (c : R ≃+* R) : MulAut (GL (Fin n) R) :=
  MulAut.conj (weylLong n R) * BaseChange.Unitary.inverseTransposeAut *
    BaseChange.Unitary.generalLinearCoeffAut c

theorem revTwist_entry (c : R ≃+* R) (X : GL (Fin n) R) (i j : Fin n) :
    (revTwist c X).val i j = c ((X⁻¹).val j.rev i.rev) := by
  change (weylLong n R * _ * (weylLong n R)⁻¹ : GL (Fin n) R) i j = _
  rw [weylLong, permutation_conjugate_entry]
  rfl

theorem revTwist_revTwist {c : R ≃+* R} (hc : ∀ x, c (c x) = x) (X : GL (Fin n) R) :
    revTwist c (revTwist c X) = X := by
  apply Units.ext
  ext i j
  rw [revTwist_entry, ← map_inv, revTwist_entry, inv_inv, Fin.rev_rev, Fin.rev_rev, hc]

theorem revTwist_one_entry (c : R ≃+* R) (i j : Fin n) :
    c ((1 : Matrix (Fin n) (Fin n) R) j.rev i.rev) = (1 : Matrix (Fin n) (Fin n) R) i j := by
  by_cases hij : i = j
  · rw [hij, one_apply_eq, one_apply_eq, map_one]
  · rw [one_apply_ne (fun h => hij (Fin.rev_injective h).symm), one_apply_ne hij, map_zero]

theorem revTwist_mem_upperUnipotent (c : R ≃+* R) {X : GL (Fin n) R}
    (hX : X ∈ upperUnipotent n R) : revTwist c X ∈ upperUnipotent n R := by
  have hX' := (mem_upperUnipotent_iff _ _ _).mp ((upperUnipotent n R).inv_mem hX)
  rw [mem_upperUnipotent_iff]
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · rw [revTwist_entry, hX'.1 _ _ (Fin.rev_lt_rev.mpr hji), map_zero]
  · rw [revTwist_entry, hX'.2, map_one]

theorem revTwist_mem_lowerUnipotent (c : R ≃+* R) {X : GL (Fin n) R}
    (hX : X ∈ lowerUnipotent n R) : revTwist c X ∈ lowerUnipotent n R := by
  have hX' := (mem_lowerUnipotent_iff _ _ _).mp ((lowerUnipotent n R).inv_mem hX)
  rw [mem_lowerUnipotent_iff]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [revTwist_entry, hX'.1 _ _ (Fin.rev_lt_rev.mpr hij), map_zero]
  · rw [revTwist_entry, hX'.2, map_one]

theorem revTwist_isDiag {L : Type*} [Field L] (c : L ≃+* L) {X : GL (Fin n) L}
    (hX : X.val.IsDiag) : (revTwist c X).val.IsDiag := by
  have hX' : (X⁻¹).val.IsDiag := by
    obtain ⟨d, rfl⟩ := BruhatNormalForm.exists_diagonalUnits_of_isDiag hX
    rw [← map_inv]
    exact BruhatNormalForm.isDiag_diagonalUnits _
  intro i j hij
  rw [revTwist_entry, hX' (fun h => hij (Fin.rev_injective h).symm), map_zero]

theorem revTwist_mem_integralMatrices {L : Type*} [Field L] [ValuativeRel L] {c : L ≃+* L}
    (hc : ∀ x, x ∈ (ValuativeRel.valuation L).integer → c x ∈ (ValuativeRel.valuation L).integer)
    {X : GL (Fin n) L} (hX : X ∈ BaseChange.Unitary.integralMatrices L n) :
    revTwist c X ∈ BaseChange.Unitary.integralMatrices L n := by
  rw [BaseChange.Unitary.mem_integralMatrices_iff] at hX ⊢
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [revTwist_entry]
    exact hc _ (hX.2 _ _)
  · rw [← map_inv, revTwist_entry, inv_inv]
    exact hc _ (hX.1 _ _)

theorem continuous_revTwist [TopologicalSpace R] [IsTopologicalRing R] {c : R ≃+* R}
    (hc : Continuous c) : Continuous (revTwist (n := n) c) := by
  rw [Units.continuous_iff]
  constructor
  · refine continuous_matrix fun i j => ?_
    change Continuous fun X : GL (Fin n) R => (revTwist c X).val i j
    simp only [revTwist_entry]
    exact hc.comp ((Units.continuous_coe_inv.matrix_elem _ _))
  · refine continuous_matrix fun i j => ?_
    change Continuous fun X : GL (Fin n) R => ((revTwist c X)⁻¹).val i j
    simp only [← map_inv, revTwist_entry, inv_inv]
    exact hc.comp (Units.continuous_val.matrix_elem _ _)

section Block

variable {k : ℕ}

/-- On a block at coordinates `ι`, the twist is the twist of the block placed at the mirrored
coordinates `ι'`. -/
theorem revTwist_blockEmbed (c : R ≃+* R) {ι ι' : Fin k ↪ Fin n}
    (h : ∀ a, ι' a.rev = (ι a).rev) (Y : GL (Fin k) R) :
    revTwist c (blockEmbed ι Y) = blockEmbed ι' (revTwist c Y) := by
  have h' (a : Fin k) : (ι' a).rev = ι a.rev := by
    rw [← Fin.rev_rev (ι a.rev), ← h, Fin.rev_rev]
  apply Units.ext
  ext i j
  rw [revTwist_entry, ← map_inv]
  by_cases hi : i ∈ Set.range ι'
  · by_cases hj : j ∈ Set.range ι'
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [h', h', blockEmbed_apply_range, blockEmbed_apply_range, revTwist_entry]
    · have hj' : j.rev ∉ Set.range ι := by
        rintro ⟨b, hb⟩
        exact hj ⟨b.rev, by rw [h, hb, Fin.rev_rev]⟩
      rw [blockEmbed_apply_left ι _ hj', blockEmbed_apply_right ι' _ i hj, revTwist_one_entry]
  · have hi' : i.rev ∉ Set.range ι := by
      rintro ⟨a, ha⟩
      exact hi ⟨a.rev, by rw [h, ha, Fin.rev_rev]⟩
    rw [blockEmbed_apply_right ι _ j.rev hi', blockEmbed_apply_left ι' _ hi j, revTwist_one_entry]

end Block

section Disjoint

variable {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- A product of block embeddings at disjoint coordinates: rows in the first block are those
of the first factor, the other rows are those of the second. -/
theorem blockEmbed_mul_blockEmbed_apply {ι : β ↪ Fin n} {ι' : γ ↪ Fin n}
    (hd : ∀ a b, ι a ≠ ι' b) (Y : GL β R) (Z : GL γ R) (i j : Fin n) :
    (blockEmbed ι Y * blockEmbed ι' Z).val i j =
      if i ∈ Set.range ι then (blockEmbed ι Y).val i j else (blockEmbed ι' Z).val i j := by
  rw [Units.val_mul, Matrix.mul_apply]
  split_ifs with hi
  · have hk (l : Fin n) : (blockEmbed ι Y).val i l * (blockEmbed ι' Z).val l j =
        (blockEmbed ι Y).val i l * (1 : Matrix (Fin n) (Fin n) R) l j := by
      by_cases hl : l ∈ Set.range ι
      · obtain ⟨a, rfl⟩ := hl
        rw [blockEmbed_apply_left ι' Z (fun ⟨b, hb⟩ => hd a b hb.symm)]
      · rw [blockEmbed_apply_right ι Y i hl, one_apply_ne (fun h => hl (by rw [← h]; exact hi)), zero_mul,
          zero_mul]
    simp_rw [hk]
    rw [← Matrix.mul_apply, Matrix.mul_one]
  · simp_rw [blockEmbed_apply_left ι Y hi]
    rw [← Matrix.mul_apply, Matrix.one_mul]

/-- Block embeddings at disjoint coordinates commute. -/
theorem blockEmbed_commute {ι : β ↪ Fin n} {ι' : γ ↪ Fin n} (hd : ∀ a b, ι a ≠ ι' b)
    (Y : GL β R) (Z : GL γ R) : Commute (blockEmbed ι Y) (blockEmbed ι' Z) := by
  apply Units.ext
  ext i j
  rw [blockEmbed_mul_blockEmbed_apply hd,
    blockEmbed_mul_blockEmbed_apply (fun b a => (hd a b).symm)]
  by_cases hi : i ∈ Set.range ι
  · have hi' : i ∉ Set.range ι' := by
      rintro ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := hi
      exact hd a b ha
    simp only [hi, hi', ↓reduceIte]
  · by_cases hi' : i ∈ Set.range ι'
    · simp only [hi, hi', ↓reduceIte]
    · simp only [hi, hi', ↓reduceIte]
      rw [blockEmbed_apply_left ι Y hi, blockEmbed_apply_left ι' Z hi']

end Disjoint

end

end Langlands.GeneralLinear
