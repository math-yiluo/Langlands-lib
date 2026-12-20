import Langlands.Endoscopy.Classical.UnitaryParabolic

/-! # The standard Levi product in the signed unitary group -/

noncomputable section
namespace Langlands.Endoscopy.QuasiSplitUnitary

open GeneralLinear SelfDualBlocks SplitBC SplitBC.LeviBlocks
open scoped _root_.Matrix

universe u v
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  (σ : L ≃ₐ[K] L) (hσ : σ * σ = 1) (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)

namespace Levi

/-- The block diagonal subgroup inside the signed unitary group. -/
abbrev subgroup : Subgroup (groupOf σ (size b n)) :=
  ((shape (cutLabel b c)).leviSubgroup L).comap (groupOf σ (size b n)).subtype

private theorem diag_aux (p : c.Blocks L × GeneralLinear (size b (n - c.last)) L) :
    IsBlockDiagonal (cutLabel b c) (leviHom b c L p).val :=
  (mem_leviSubgroup_iff L (cutLabel_monotone c) _).mp (leviHom_mem_leviSubgroup c p.1 p.2)

private theorem twist_zero (g : GeneralLinear (size b n) L)
    (hg : IsBlockDiagonal (cutLabel b c) (g⁻¹).val) {i j : Index b n}
    (hij : cutLabel b c i ≠ cutLabel b c j) : glTwist σ _ hσ g i j = 0 := by
  rw [glTwist_entry, hg _ _ (by rw [cutLabel_isSelfDual c, cutLabel_isSelfDual c]; omega),
    map_zero, mul_zero]

private theorem diag_twist (p : c.Blocks L × GeneralLinear (size b (n - c.last)) L) :
    IsBlockDiagonal (cutLabel b c) (glTwist σ _ hσ (leviHom b c L p)).val := by
  intro i j hij
  exact twist_zero σ hσ b c _ (by rw [← map_inv]; exact diag_aux b c p⁻¹) hij

/-- Keep the left and middle blocks of the block embedding, using the unitary twist
on the reflected blocks. -/
def assemble : c.Blocks L × GeneralLinear (size b (n - c.last)) L →*
    Matrix (Index b n) (Index b n) L where
  toFun p := Matrix.of fun i j => if cutLabel b c i ≤ 0 then leviHom b c L p i j
    else glTwist σ _ hσ (leviHom b c L p) i j
  map_one' := by ext i j; simp
  map_mul' p q := by
    ext i j
    simp only [Matrix.of_apply, map_mul, Units.val_mul, Matrix.mul_apply]
    split <;> apply Finset.sum_congr rfl <;> intro k _
    · by_cases hik : cutLabel b c i = cutLabel b c k
      · rw [ite_eq_left (by omega : cutLabel b c k ≤ 0)]
      · rw [diag_aux b c p i k hik, zero_mul, zero_mul]
    · by_cases hik : cutLabel b c i = cutLabel b c k
      · rw [ite_eq_right (by omega : ¬ cutLabel b c k ≤ 0)]
      · rw [diag_twist σ hσ b c p i k hik, zero_mul, zero_mul]

/-- Block insertion, with the central block still allowed to be arbitrary. -/
def insertBlocks : c.Blocks L × GeneralLinear (size b (n - c.last)) L →*
    GeneralLinear (size b n) L := (assemble σ hσ b c).toHomUnits

theorem insertBlocks_apply (p : c.Blocks L × GeneralLinear (size b (n - c.last)) L)
    (i j : Index b n) :
    insertBlocks σ hσ b c p i j = if cutLabel b c i ≤ 0 then leviHom b c L p i j
      else glTwist σ _ hσ (leviHom b c L p) i j := rfl

theorem insertBlocks_diagonal (p : c.Blocks L × GeneralLinear (size b (n - c.last)) L) :
    IsBlockDiagonal (cutLabel b c) (insertBlocks σ hσ b c p).val := by
  intro i j hij
  rw [insertBlocks_apply, diag_aux b c p i j hij, diag_twist σ hσ b c p i j hij, ite_self]

theorem insertBlocks_left (p : c.Blocks L × GeneralLinear (size b (n - c.last)) L)
    (k : c.ends) (i j : Fin (c.width k)) :
    insertBlocks σ hσ b c p (blockPos b c k i) (blockPos b c k j) = p.1 k i j := by
  rw [insertBlocks_apply, cutLabel_blockPos, ite_eq_left (key_neg c k.2).le, leviHom_blockPos]

theorem insertBlocks_middle (p : c.Blocks L × GeneralLinear (size b (n - c.last)) L)
    (i j : Index b (n - c.last)) :
    insertBlocks σ hσ b c p (middlePos b c i) (middlePos b c j) = p.2 i j := by
  rw [insertBlocks_apply, cutLabel_middlePos, ite_eq_left le_rfl, leviHom_middlePos]

/-- In reflected coordinates each wing is the conjugate inverse transpose,
with both signs prescribed by the ambient signed antidiagonal. -/
theorem insertBlocks_right (p : c.Blocks L × GeneralLinear (size b (n - c.last)) L)
    (k : c.ends) (i j : Fin (c.width k)) :
    insertBlocks σ hσ b c p (blockPos b c k i).rev (blockPos b c k j).rev =
      (-1 : L) ^ (blockPos b c k i).rev.val * (-1 : L) ^ (blockPos b c k j).rev.val *
        σ ((p.1 k)⁻¹ j i) := by
  have h := key_neg c k.2
  rw [insertBlocks_apply, cutLabel_rev_blockPos, ite_eq_right (by omega : ¬ -key c k ≤ 0),
    glTwist_entry, Fin.rev_rev, Fin.rev_rev, ← map_inv, leviHom_blockPos]
  rfl

private theorem middle_rev (i : Index b (n - c.last)) :
    (middlePos b c i).rev = middlePos b c i.rev := by
  apply Fin.ext
  rw [Fin.val_rev, middlePos_val, middlePos_val, Fin.val_rev]
  have := last_le c
  have hi := i.isLt
  cases b <;> simp only [size] at * <;> omega

/-- The two signs from shifting the middle indices by `c.last` cancel. -/
theorem twist_middle (g : GeneralLinear (size b n) L) (h : GeneralLinear (size b (n - c.last)) L)
    (he : ∀ i j, g⁻¹ (middlePos b c i) (middlePos b c j) = h⁻¹ i j)
    (i j : Index b (n - c.last)) :
    glTwist σ _ hσ g (middlePos b c i) (middlePos b c j) = glTwist σ _ hσ h i j := by
  rw [glTwist_entry, glTwist_entry, middle_rev, middle_rev, he, middlePos_val, middlePos_val,
    pow_add, pow_add, mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem insertBlocks_mem_iff (p : c.Blocks L × GeneralLinear (size b (n - c.last)) L) :
    insertBlocks σ hσ b c p ∈ groupOf σ (size b n) ↔ p.2 ∈ groupOf σ (size b (n - c.last)) := by
  rw [mem_groupOf_iff_fixed σ hσ, mem_groupOf_iff_fixed σ hσ]
  have hm := twist_middle σ hσ b c (insertBlocks σ hσ b c p) p.2 (by
    intro i j
    rw [← map_inv, insertBlocks_middle]
    rfl)
  constructor
  · intro e
    ext i j
    rw [← hm, e, insertBlocks_middle]
  intro hp
  ext i j
  by_cases hij : cutLabel b c i = cutLabel b c j
  swap
  · rw [twist_zero σ hσ b c _ (by rw [← map_inv]; exact insertBlocks_diagonal σ hσ b c p⁻¹) hij,
      insertBlocks_diagonal σ hσ b c p i j hij]
  rcases lt_trichotomy (cutLabel b c i) 0 with hi | hi | hi
  · have he := glTwist_entry σ hσ (glTwist σ _ hσ (leviHom b c L p)) i j
    rw [glTwist_glTwist] at he
    rw [glTwist_entry, ← map_inv, insertBlocks_apply, cutLabel_isSelfDual c,
      ite_eq_right (by omega : ¬ -cutLabel b c j ≤ 0), map_inv, map_inv, insertBlocks_apply,
      ite_eq_left hi.le, he]
  · obtain ⟨x, rfl⟩ := exists_middlePos_of_cutLabel c hi
    obtain ⟨y, rfl⟩ := exists_middlePos_of_cutLabel c (hij.symm.trans hi)
    rw [hm, hp, insertBlocks_middle]
  · rw [glTwist_entry, ← map_inv, insertBlocks_apply, cutLabel_isSelfDual c,
      ite_eq_left (by omega : -cutLabel b c j ≤ 0), map_inv, insertBlocks_apply,
      ite_eq_right hi.not_ge, glTwist_entry]

private theorem left_positions {i j : Index b n} (hi : cutLabel b c i < 0)
    (he : cutLabel b c i = cutLabel b c j) :
    ∃ (k : c.ends) (x y : Fin (c.width k)), blockPos b c k x = i ∧ blockPos b c k y = j := by
  have hlt : i.val < c.last := lt_of_not_ge (fun h => hi.not_ge (cutLabel_nonneg c h))
  obtain ⟨k, x, rfl⟩ := exists_blockPos c hlt
  obtain ⟨y, hy⟩ := exists_blockPos_of_cutLabel c (he.symm.trans (cutLabel_blockPos c k x))
  exact ⟨k, x, y, rfl, hy⟩

theorem diagonal (g : subgroup σ b c) :
    IsBlockDiagonal (cutLabel b c) g.val.val.val :=
  (mem_leviSubgroup_iff L (cutLabel_monotone c) _).mp g.2

/-- Restrict the matrix and its inverse to the left blocks and the middle. -/
def extract (g : subgroup σ b c) : c.Blocks L × GeneralLinear (size b (n - c.last)) L :=
  blockUnits c g.val.val (diagonal σ b c g) (diagonal σ b c g⁻¹)

theorem insertBlocks_extract (g : subgroup σ b c) :
    insertBlocks σ hσ b c (extract σ b c g) = g.val.val := by
  ext i j
  by_cases hij : cutLabel b c i = cutLabel b c j
  swap
  · rw [insertBlocks_diagonal σ hσ b c _ i j hij, diagonal σ b c g i j hij]
  rcases lt_trichotomy (cutLabel b c i) 0 with hi | hi | hi
  · obtain ⟨k, x, y, rfl, rfl⟩ := left_positions b c hi hij
    rw [insertBlocks_left]
    rfl
  · obtain ⟨x, rfl⟩ := exists_middlePos_of_cutLabel c hi
    obtain ⟨y, rfl⟩ := exists_middlePos_of_cutLabel c (hij.symm.trans hi)
    rw [insertBlocks_middle]
    rfl
  · obtain ⟨k, x, y, hx, hy⟩ := left_positions b c (i := i.rev) (j := j.rev)
      (by rw [cutLabel_isSelfDual c]; omega) (by rw [cutLabel_isSelfDual c, cutLabel_isSelfDual c, hij])
    have h := glTwist_entry σ hσ g.val.val i j
    rw [(mem_groupOf_iff_fixed σ hσ _).mp g.val.2] at h
    rw [h, ← hx, ← hy, ← show (blockPos b c k x).rev = i by rw [hx, Fin.rev_rev],
      ← show (blockPos b c k y).rev = j by rw [hy, Fin.rev_rev], insertBlocks_right]
    rfl

include hσ in
theorem extract_mem (g : subgroup σ b c) :
    (extract σ b c g).2 ∈ groupOf σ (size b (n - c.last)) := by
  rw [← insertBlocks_mem_iff σ hσ b c, insertBlocks_extract]
  exact g.val.2

/-- Insert a tuple of linear blocks and a unitary middle block into the Levi. -/
def embed (p : c.Blocks L × groupOf σ (size b (n - c.last))) : subgroup σ b c :=
  ⟨⟨insertBlocks σ hσ b c (p.1, p.2.val), (insertBlocks_mem_iff σ hσ b c _).mpr p.2.2⟩,
    (mem_leviSubgroup_iff L (cutLabel_monotone c) _).mpr (insertBlocks_diagonal σ hσ b c _)⟩

theorem extract_embed (p : c.Blocks L × groupOf σ (size b (n - c.last))) :
    extract σ b c (embed σ hσ b c p) = (p.1, p.2.val) := by
  refine Prod.ext (funext fun k => Units.ext (Matrix.ext fun i j => ?_))
    (Units.ext (Matrix.ext fun i j => ?_))
  · exact insertBlocks_left σ hσ b c (p.1, p.2.val) k i j
  · exact insertBlocks_middle σ hσ b c (p.1, p.2.val) i j

/-- The algebraic product of the general linear factors and the smaller unitary group. -/
def productEquiv : (c.Blocks L × groupOf σ (size b (n - c.last))) ≃* subgroup σ b c where
  toFun := embed σ hσ b c
  invFun g := ((extract σ b c g).1, ⟨_, extract_mem σ hσ b c g⟩)
  left_inv p := by
    have he := extract_embed σ hσ b c p
    have hf := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    exact Prod.ext hf (Subtype.ext hs)
  right_inv g := Subtype.ext (Subtype.ext (insertBlocks_extract σ hσ b c g))
  map_mul' p q := Subtype.ext (Subtype.ext (map_mul (insertBlocks σ hσ b c)
    (p.1, p.2.val) (q.1, q.2.val)))

variable [TopologicalSpace L] [IsTopologicalRing L] (hc : Continuous σ)

include hc in
theorem continuous_insertBlocks : Continuous (insertBlocks σ hσ b c) := by
  have hl : Continuous (leviHom b c L) := continuous_leviHom c
  have hv : Continuous fun p => (insertBlocks σ hσ b c p).val := by
    refine continuous_matrix fun i j => ?_
    simp only [insertBlocks_apply]
    by_cases hi : cutLabel b c i ≤ 0
    · simp only [ite_eq_left hi]
      exact (Units.continuous_val.comp hl).matrix_elem i j
    · simp only [ite_eq_right hi]
      exact (Units.continuous_val.comp ((continuous_glTwist σ _ hσ hc).comp hl)).matrix_elem i j
  refine Units.continuous_iff.mpr ⟨hv, ?_⟩
  simp only [← map_inv]
  exact hv.comp continuous_inv

/-- The product decomposition as a topological group isomorphism in the matrix topologies. -/
def continuousProductEquiv : (c.Blocks L × groupOf σ (size b (n - c.last))) ≃ₜ* subgroup σ b c where
  toMulEquiv := productEquiv σ hσ b c
  continuous_toFun := (((continuous_insertBlocks σ hσ b c hc).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hg : Continuous fun g : subgroup σ b c => g.val.val :=
      continuous_subtype_val.comp continuous_subtype_val
    have hv := Units.continuous_val.comp hg
    have hi := Units.continuous_coe_inv.comp hg
    refine Continuous.prodMk (continuous_pi fun k => Units.continuous_iff.mpr ⟨?_, ?_⟩)
      (Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _)
    · exact hv.matrix_submatrix _ _
    · exact hi.matrix_submatrix _ _
    · exact hv.matrix_submatrix _ _
    · exact hi.matrix_submatrix _ _

theorem continuousProductEquiv_apply (p : c.Blocks L × groupOf σ (size b (n - c.last))) :
    (continuousProductEquiv σ hσ b c hc p).val.val = insertBlocks σ hσ b c (p.1, p.2.val) := rfl

theorem continuousProductEquiv_symm_apply (g : subgroup σ b c) :
    (continuousProductEquiv σ hσ b c hc).symm g =
      ((extract σ b c g).1, ⟨_, extract_mem σ hσ b c g⟩) := rfl

end Levi
end Langlands.Endoscopy.QuasiSplitUnitary
