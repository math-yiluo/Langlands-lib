import Langlands.Representation.Jacquet.IwahoriContraction
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof
import Langlands.Representation.Conductor.SphericalCyclicity.Parahoric
import Langlands.Group.GL.PrincipalBlockFactorizationProof
import Langlands.Group.GL.OppositeBlocks

/-! # Iwahori contraction at diagonal elements with block-ordered valuations

For a nonarchimedean local field `E`, a block shape `B` of `m + 1` and a diagonal matrix
`g = diag(d₀, …, d_m)` whose entry valuations are constant on each block and strictly
increase from one block to the next, every positive principal congruence subgroup of
`GL_{m+1}(E)` satisfies the Iwahori factorization and contraction conditions of
`IsIwahoriContraction` relative to the upper block radical, the block Levi and the opposite
block radical, with contracting element `g`.  See the paired Markdown.
-/

noncomputable section

namespace Langlands.GeneralLinear.BlockShape

variable {n : ℕ} (B : BlockShape n) {R : Type*} [CommRing R]

/-- The block of the coordinate `B.index i r` is `i`. -/
theorem coordinateBlock_index_eq (i : Fin B.length) (r : Fin (B.size i)) :
    B.coordinateBlock (B.index i r) = i := by
  change (B.indexEquiv.symm (B.indexEquiv ⟨i, r⟩)).1 = i
  rw [Equiv.symm_apply_apply]

/-- The block of the coordinate numbered by `p` is the first component of `p`. -/
theorem coordinateBlock_indexEquiv (p : B.Index) : B.coordinateBlock (B.indexEquiv p) = p.1 :=
  congrArg Sigma.fst (B.indexEquiv.symm_apply_apply p)

/-- A matrix of the block upper parabolic vanishes strictly below the diagonal blocks. -/
theorem apply_eq_zero_of_mem_parabolic {g : GeneralLinear n R} (hg : g ∈ B.parabolic R)
    {x z : Fin n} (h : B.coordinateBlock z < B.coordinateBlock x) : g x z = 0 := by
  obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, s⟩, rfl⟩ := B.indexEquiv.surjective z
  have h' : j < i := by
    simpa only [coordinateBlock_indexEquiv] using h
  exact (B.mem_parabolic_iff R g).1 hg i j r s h'

/-- A matrix of the opposite block parabolic vanishes strictly above the diagonal blocks. -/
theorem apply_eq_zero_of_mem_oppositeParabolic {g : GeneralLinear n R}
    (hg : g ∈ B.oppositeParabolic R) {x z : Fin n}
    (h : B.coordinateBlock x < B.coordinateBlock z) : g x z = 0 := by
  obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, s⟩, rfl⟩ := B.indexEquiv.surjective z
  have h' : i < j := by
    simpa only [coordinateBlock_indexEquiv] using h
  exact (B.mem_oppositeParabolic_iff R g).1 hg i j r s h'

/-- Diagonal blocks with identity blocks agree with the identity matrix. -/
private theorem apply_eq_one_of_blocks {g : GeneralLinear n R}
    (hd : ∀ (i : Fin B.length) (a b : Fin (B.size i)),
      g (B.index i a) (B.index i b) = if a = b then 1 else 0) {x z : Fin n}
    (h : B.coordinateBlock x = B.coordinateBlock z) :
    g x z = (1 : Matrix (Fin n) (Fin n) R) x z := by
  obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, s⟩, rfl⟩ := B.indexEquiv.surjective z
  have hij : i = j := by
    simpa only [coordinateBlock_indexEquiv] using h
  subst hij
  refine (hd i r s).trans ?_
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left rfl, Matrix.one_apply_eq]
  · rw [ite_eq_right hrs, Matrix.one_apply_ne]
    intro he
    exact hrs (eq_of_heq (Sigma.mk.inj_iff.mp (B.indexEquiv.injective he)).2)

/-- The upper block radical has identity diagonal blocks. -/
theorem apply_eq_one_of_mem_unipotentSubgroup {g : GeneralLinear n R}
    (hg : g ∈ B.unipotentSubgroup R) {x z : Fin n}
    (h : B.coordinateBlock x = B.coordinateBlock z) :
    g x z = (1 : Matrix (Fin n) (Fin n) R) x z :=
  B.apply_eq_one_of_blocks ((B.mem_unipotentSubgroup_iff R g).1 hg).2 h

/-- The opposite block radical has identity diagonal blocks. -/
theorem apply_eq_one_of_mem_oppositeUnipotentSubgroup {g : GeneralLinear n R}
    (hg : g ∈ B.oppositeUnipotentSubgroup R) {x z : Fin n}
    (h : B.coordinateBlock x = B.coordinateBlock z) :
    g x z = (1 : Matrix (Fin n) (Fin n) R) x z :=
  B.apply_eq_one_of_blocks ((B.mem_oppositeUnipotentSubgroup_iff R g).1 hg).2 h

/-- A matrix of the block Levi vanishes off the diagonal blocks. -/
theorem apply_eq_zero_of_mem_leviSubgroup {g : GeneralLinear n R} (hg : g ∈ B.leviSubgroup R)
    {x z : Fin n} (h : B.coordinateBlock x ≠ B.coordinateBlock z) : g x z = 0 := by
  obtain ⟨m, rfl⟩ := hg
  obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, s⟩, rfl⟩ := B.indexEquiv.surjective z
  have h' : i ≠ j := by
    simpa only [coordinateBlock_indexEquiv] using h
  exact B.leviEmbedding_apply_ne R m r s h'

/-- An invertible matrix vanishing off the diagonal blocks lies in the block Levi. -/
theorem mem_leviSubgroup_of_apply_eq_zero {g : GeneralLinear n R}
    (h : ∀ x z : Fin n, B.coordinateBlock x ≠ B.coordinateBlock z → g x z = 0) :
    g ∈ B.leviSubgroup R := by
  have h' : ∀ (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j)), i ≠ j →
      g (B.index i a) (B.index j b) = 0 := fun i j a b hij =>
    h _ _ (by rwa [B.coordinateBlock_index_eq, B.coordinateBlock_index_eq])
  let p : B.parabolic R := ⟨g, (B.mem_parabolic_iff R g).2 fun i j a b hji =>
    h' i j a b (ne_of_gt hji)⟩
  refine ⟨B.leviProjection R p, ?_⟩
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
  change B.leviEmbedding R (B.leviProjection R p) (B.index i a) (B.index j b) =
    g (B.index i a) (B.index j b)
  by_cases hij : i = j
  · subst j
    rw [BlockShape.leviEmbedding_apply_same, BlockShape.leviProjection_apply]
  · rw [B.leviEmbedding_apply_ne R _ a b hij, h' i j a b hij]

/-- The deviation from the identity of an element of the upper block radical is
supported strictly above the diagonal blocks. -/
theorem coordinateBlock_lt_of_mem_unipotentSubgroup {g : GeneralLinear n R}
    (hg : g ∈ B.unipotentSubgroup R) {x z : Fin n}
    (h : g x z - (1 : Matrix (Fin n) (Fin n) R) x z ≠ 0) :
    B.coordinateBlock x < B.coordinateBlock z := by
  rcases lt_trichotomy (B.coordinateBlock x) (B.coordinateBlock z) with hxz | hxz | hxz
  · exact hxz
  · exact absurd (sub_eq_zero.2 (B.apply_eq_one_of_mem_unipotentSubgroup hg hxz)) h
  · have hne : x ≠ z := by
      rintro rfl
      exact lt_irrefl _ hxz
    rw [B.apply_eq_zero_of_mem_parabolic ((B.mem_unipotentSubgroup_iff R g).1 hg).1 hxz,
      Matrix.one_apply_ne hne, sub_zero] at h
    exact absurd rfl h

/-- The deviation from the identity of an element of the opposite block radical is
supported strictly below the diagonal blocks. -/
theorem coordinateBlock_lt_of_mem_oppositeUnipotentSubgroup {g : GeneralLinear n R}
    (hg : g ∈ B.oppositeUnipotentSubgroup R) {x z : Fin n}
    (h : g x z - (1 : Matrix (Fin n) (Fin n) R) x z ≠ 0) :
    B.coordinateBlock z < B.coordinateBlock x := by
  rcases lt_trichotomy (B.coordinateBlock z) (B.coordinateBlock x) with hxz | hxz | hxz
  · exact hxz
  · exact absurd (sub_eq_zero.2
      (B.apply_eq_one_of_mem_oppositeUnipotentSubgroup hg hxz.symm)) h
  · have hne : x ≠ z := by
      rintro rfl
      exact lt_irrefl _ hxz
    rw [B.apply_eq_zero_of_mem_oppositeParabolic
        ((B.mem_oppositeUnipotentSubgroup_iff R g).1 hg).1 hxz,
      Matrix.one_apply_ne hne, sub_zero] at h
    exact absurd rfl h

/-- The deviation from the identity of an element of the block Levi is supported on the
diagonal blocks. -/
theorem coordinateBlock_eq_of_mem_leviSubgroup {g : GeneralLinear n R}
    (hg : g ∈ B.leviSubgroup R) {x z : Fin n}
    (h : g x z - (1 : Matrix (Fin n) (Fin n) R) x z ≠ 0) :
    B.coordinateBlock x = B.coordinateBlock z := by
  by_contra hxz
  have hne : x ≠ z := by
    rintro rfl
    exact hxz rfl
  rw [B.apply_eq_zero_of_mem_leviSubgroup hg hxz, Matrix.one_apply_ne hne, sub_zero] at h
  exact h rfl

end Langlands.GeneralLinear.BlockShape

namespace Langlands.Jacquet

open Langlands.GeneralLinear Langlands.Conductor Filter Topology Matrix

universe u

section Entries

variable {E : Type u} [Field E]

/-- Entries of a conjugate by an invertible diagonal matrix. -/
theorem diagonalUnits_conj_apply {n : ℕ} (μ : Fin n → Eˣ) (y : GL (Fin n) E) (x z : Fin n) :
    ((Iwasawa.diagonalUnits μ * y * (Iwasawa.diagonalUnits μ)⁻¹ : GL (Fin n) E) :
        Matrix (Fin n) (Fin n) E) x z =
      (μ x : E) * y x z * ((μ z)⁻¹ : Eˣ) := by
  rw [← map_inv]
  exact Iwasawa.diagonalUnits_mul_mul_apply μ μ⁻¹ y x z

/-- The deviation from the identity of a diagonal conjugate. -/
theorem diagonalUnits_conj_sub_one {n : ℕ} (μ : Fin n → Eˣ) (y : GL (Fin n) E) (x z : Fin n) :
    ((Iwasawa.diagonalUnits μ * y * (Iwasawa.diagonalUnits μ)⁻¹ : GL (Fin n) E) :
        Matrix (Fin n) (Fin n) E) x z - (1 : Matrix (Fin n) (Fin n) E) x z =
      ((μ x : E) * ((μ z)⁻¹ : Eˣ)) * (y x z - (1 : Matrix (Fin n) (Fin n) E) x z) := by
  rw [diagonalUnits_conj_apply]
  rcases eq_or_ne x z with rfl | hxz
  · rw [Matrix.one_apply_eq]
    linear_combination Units.mul_inv (μ x)
  · rw [Matrix.one_apply_ne hxz, sub_zero, sub_zero]
    ring

end Entries

section Valuation

variable {E : Type u} [Field E] [ValuativeRel E]

local notation "𝒱" => ValuativeRel.valuation E

/-- A diagonal conjugate lies in a principal level subgroup when every entry of the
deviation from the identity, scaled by the corresponding ratio, is small enough. -/
theorem diagonalUnits_conj_mem_principalLevelSubgroup {ϖ : Eˣ}
    (hϖ : Iwasawa.IsUniformizingElement 𝒱 ϖ) {m a : ℕ} (μ : Fin (m + 1) → Eˣ)
    (y : GL (Fin (m + 1)) E)
    (h₁ : ∀ x z, 𝒱 ((μ x : E) * ((μ z)⁻¹ : Eˣ)) *
      𝒱 (y x z - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) x z) ≤ 𝒱 (ϖ : E) ^ a)
    (h₂ : ∀ x z, 𝒱 ((μ x : E) * ((μ z)⁻¹ : Eˣ)) *
      𝒱 ((y⁻¹ : GL (Fin (m + 1)) E) x z - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) x z) ≤
        𝒱 (ϖ : E) ^ a) :
    Iwasawa.diagonalUnits μ * y * (Iwasawa.diagonalUnits μ)⁻¹ ∈
      principalLevelSubgroup E m a := by
  rw [SphericalCyclicity.mem_principalLevelSubgroup_iff hϖ]
  refine ⟨fun x z => ?_, fun x z => ?_⟩
  · rw [diagonalUnits_conj_sub_one, map_mul]
    exact h₁ x z
  · have hinv : (Iwasawa.diagonalUnits μ * y * (Iwasawa.diagonalUnits μ)⁻¹)⁻¹ =
        Iwasawa.diagonalUnits μ * y⁻¹ * (Iwasawa.diagonalUnits μ)⁻¹ := by
      group
    rw [hinv, diagonalUnits_conj_sub_one, map_mul]
    exact h₂ x z

/-- A diagonal conjugate of an element of level `b` lies in level `a` when the deviations of
the element and of its inverse are supported where the scaled ratio is small enough. -/
theorem diagonalUnits_conj_mem_of_support {ϖ : Eˣ}
    (hϖ : Iwasawa.IsUniformizingElement 𝒱 ϖ) {m a b : ℕ} (μ : Fin (m + 1) → Eˣ)
    {y : GL (Fin (m + 1)) E} (hy : y ∈ principalLevelSubgroup E m b)
    (S : Fin (m + 1) → Fin (m + 1) → Prop)
    (hS : ∀ x z, y x z - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) x z ≠ 0 → S x z)
    (hS' : ∀ x z, (y⁻¹ : GL (Fin (m + 1)) E) x z -
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) x z ≠ 0 → S x z)
    (hμ : ∀ x z, S x z →
      𝒱 ((μ x : E) * ((μ z)⁻¹ : Eˣ)) * 𝒱 (ϖ : E) ^ b ≤ 𝒱 (ϖ : E) ^ a) :
    Iwasawa.diagonalUnits μ * y * (Iwasawa.diagonalUnits μ)⁻¹ ∈
      principalLevelSubgroup E m a := by
  have hyb := (SphericalCyclicity.mem_principalLevelSubgroup_iff hϖ y).1 hy
  apply diagonalUnits_conj_mem_principalLevelSubgroup hϖ μ y
  · intro x z
    by_cases hd : y x z - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) x z = 0
    · rw [hd, map_zero, mul_zero]
      exact zero_le
    · exact (mul_le_mul_right (hyb.1 x z) _).trans (hμ x z (hS x z hd))
  · intro x z
    by_cases hd : (y⁻¹ : GL (Fin (m + 1)) E) x z -
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) x z = 0
    · rw [hd, map_zero, mul_zero]
      exact zero_le
    · exact (mul_le_mul_right (hyb.2 x z) _).trans (hμ x z (hS' x z hd))

/-- The valuation of a ratio of units is below one exactly when the valuations are
strictly ordered. -/
theorem valuation_mul_inv_lt_one {s t : Eˣ} :
    𝒱 ((s : E) * ((t⁻¹ : Eˣ) : E)) < 1 ↔ 𝒱 (s : E) < 𝒱 (t : E) := by
  have ht : 0 < 𝒱 (t : E) := (Valuation.pos_iff _).2 t.ne_zero
  rw [Units.val_inv_eq_inv_val, map_mul, map_inv₀, ← div_eq_mul_inv, div_lt_one₀ ht]

/-- The valuation of a ratio of units is one when the valuations agree. -/
theorem valuation_mul_inv_eq_one {s t : Eˣ} (h : 𝒱 (s : E) = 𝒱 (t : E)) :
    𝒱 ((s : E) * ((t⁻¹ : Eˣ) : E)) = 1 := by
  have ht : 𝒱 (t : E) ≠ 0 := (Valuation.ne_zero_iff _).2 t.ne_zero
  rw [Units.val_inv_eq_inv_val, map_mul, map_inv₀, h, mul_inv_cancel₀ ht]

/-- Ratios of the entries of a power of a diagonal family. -/
theorem valuation_ratio_pow {ι : Type*} (μ : ι → Eˣ) (r : ℕ) (x z : ι) :
    𝒱 (((μ ^ r) x : E) * (((μ ^ r) z)⁻¹ : Eˣ)) = 𝒱 ((μ x : E) * ((μ z)⁻¹ : Eˣ)) ^ r := by
  rw [← map_pow, Pi.pow_apply, Pi.pow_apply, ← inv_pow, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, mul_pow]

/-- Ratios of the entries of the inverse diagonal family. -/
theorem valuation_ratio_inv {ι : Type*} (μ : ι → Eˣ) (x z : ι) :
    𝒱 (((μ⁻¹) x : E) * (((μ⁻¹) z)⁻¹ : Eˣ)) = 𝒱 ((μ z : E) * ((μ x)⁻¹ : Eˣ)) := by
  rw [Pi.inv_apply, Pi.inv_apply, inv_inv, mul_comm]

/-- Powers of an element of valuation at most that of a uniformizing element eventually
push any fixed valuation below any fixed power of the uniformizing element. -/
theorem eventually_pow_mul_le {ϖ : Eˣ} (hϖ : Iwasawa.IsUniformizingElement 𝒱 ϖ)
    {ρ : ValuativeRel.ValueGroupWithZero E} (hρ : ρ ≤ 𝒱 (ϖ : E)) (t : E) (a : ℕ) :
    ∀ᶠ r in atTop, ρ ^ r * 𝒱 t ≤ 𝒱 (ϖ : E) ^ a := by
  by_cases ht : t = 0
  · refine Eventually.of_forall fun r => ?_
    rw [ht, map_zero, mul_zero]
    exact zero_le
  obtain ⟨k, hk⟩ := hϖ.2 t ht
  have hpos : 0 < 𝒱 (ϖ : E) := Iwasawa.valuation_pos 𝒱 ϖ
  filter_upwards [eventually_ge_atTop (a + k.natAbs)] with r hr
  have hle : (a : ℤ) ≤ (r : ℤ) + k := by
    omega
  calc ρ ^ r * 𝒱 t ≤ 𝒱 (ϖ : E) ^ r * 𝒱 t :=
        mul_le_mul_left (pow_le_pow_left₀ zero_le hρ r) _
    _ = 𝒱 (ϖ : E) ^ ((r : ℤ) + k) := by
        rw [hk, zpow_add₀ hpos.ne', zpow_natCast]
    _ ≤ 𝒱 (ϖ : E) ^ (a : ℤ) := zpow_le_zpow_right_of_le_one₀ hpos hϖ.1.le hle
    _ = 𝒱 (ϖ : E) ^ a := zpow_natCast _ _

end Valuation

section LocalField

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

local notation "𝒱" => ValuativeRel.valuation E

/-- A diagonal matrix whose entry valuations are constant on each block and strictly
increase from block to block contracts every positive principal congruence subgroup in the
sense of `IsIwahoriContraction`, relative to the upper block radical, the block Levi and
the opposite block radical. -/
theorem diagonalUnits_isIwahoriContraction {m : ℕ} (B : BlockShape (m + 1))
    (d : Fin (m + 1) → Eˣ)
    (hblock : ∀ x z, B.coordinateBlock x = B.coordinateBlock z → 𝒱 (d x : E) = 𝒱 (d z : E))
    (hlt : ∀ x z, B.coordinateBlock x < B.coordinateBlock z → 𝒱 (d x : E) < 𝒱 (d z : E))
    {a : ℕ} (ha : 0 < a) :
    IsIwahoriContraction (principalLevelOpenSubgroup E m a) (B.unipotentSubgroup E)
      (B.leviSubgroup E) (B.oppositeUnipotentSubgroup E) (Iwasawa.diagonalUnits d) := by
  obtain ⟨ϖ, hϖ⟩ := Iwasawa.exists_isUniformizingElement E
  have hϖ1 : 𝒱 (ϖ : E) ≤ 1 := hϖ.1.le
  have hpow1 : ∀ b : ℕ, 𝒱 (ϖ : E) ^ b ≤ 1 := fun b => pow_le_one₀ zero_le hϖ1
  have hr_eq : ∀ x z, B.coordinateBlock x = B.coordinateBlock z →
      𝒱 ((d x : E) * ((d z)⁻¹ : Eˣ)) = 1 := fun x z h =>
    valuation_mul_inv_eq_one (hblock x z h)
  have hr_lt : ∀ x z, B.coordinateBlock x < B.coordinateBlock z →
      𝒱 ((d x : E) * ((d z)⁻¹ : Eˣ)) ≤ 𝒱 (ϖ : E) := fun x z h =>
    (SphericalCyclicity.val_lt_one_iff_le_uniformizer hϖ _).1
      (valuation_mul_inv_lt_one.2 (hlt x z h))
  have hlevi : Iwasawa.diagonalUnits d ∈ B.leviSubgroup E := by
    apply B.mem_leviSubgroup_of_apply_eq_zero
    intro x z hxz
    have hne : x ≠ z := by
      rintro rfl
      exact hxz rfl
    change (Iwasawa.diagonalUnits d).val x z = 0
    rw [Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_ne _ hne]
  have hinvconj : ∀ (s : ℕ) (y : GL (Fin (m + 1)) E),
      (Iwasawa.diagonalUnits d ^ s)⁻¹ * y * Iwasawa.diagonalUnits d ^ s =
        Iwasawa.diagonalUnits ((d ^ s)⁻¹) * y * (Iwasawa.diagonalUnits ((d ^ s)⁻¹))⁻¹ := by
    intro s y
    rw [map_inv, map_pow, inv_inv]
  refine ⟨hlevi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the Iwahori factorization of a positive principal congruence subgroup
    intro k hk
    obtain ⟨⟨l, x, u⟩, he⟩ :=
      BlockShape.principalLevelSubgroup_iwahoriProduct_surjective E m B a ha
        ⟨k, (show k ∈ principalLevelSubgroup E m a from hk)⟩
    have hk' : k = l.val * x.val * u.val := (congrArg Subtype.val he).symm
    exact ⟨l.val, l.property, x.val, x.property, u.val, u.property, hk'⟩
  · -- conjugation by `g` preserves the upper part
    rintro u ⟨huK, huN⟩
    refine ⟨?_, (Subgroup.mem_normalizer_iff.1
      (B.leviSubgroup_le_normalizer_unipotentSubgroup E hlevi) u).1 huN⟩
    exact diagonalUnits_conj_mem_of_support hϖ d huK
      (fun x z => B.coordinateBlock x < B.coordinateBlock z)
      (fun x z h => B.coordinateBlock_lt_of_mem_unipotentSubgroup huN h)
      (fun x z h => B.coordinateBlock_lt_of_mem_unipotentSubgroup (inv_mem huN) h)
      (fun x z h => mul_le_of_le_one_left' ((hr_lt x z h).trans hϖ1))
  · -- conjugation by `g⁻¹` preserves the Levi part
    rintro y ⟨hyK, hyM⟩
    have hM : (Iwasawa.diagonalUnits d)⁻¹ * y * Iwasawa.diagonalUnits d ∈ B.leviSubgroup E :=
      mul_mem (mul_mem (inv_mem hlevi) hyM) hlevi
    refine ⟨?_, hM⟩
    have e := hinvconj 1 y
    rw [pow_one] at e
    change (Iwasawa.diagonalUnits d)⁻¹ * y * Iwasawa.diagonalUnits d ∈
      principalLevelSubgroup E m a
    rw [e]
    refine diagonalUnits_conj_mem_of_support hϖ _ hyK
      (fun x z => B.coordinateBlock x = B.coordinateBlock z)
      (fun x z h => B.coordinateBlock_eq_of_mem_leviSubgroup hyM h)
      (fun x z h => B.coordinateBlock_eq_of_mem_leviSubgroup (inv_mem hyM) h)
      (fun x z h => ?_)
    rw [valuation_ratio_inv, valuation_ratio_pow, pow_one, hr_eq z x h.symm, one_mul]
  · -- conjugation by `g⁻¹` preserves the lower part
    rintro l ⟨hlK, hlN⟩
    have hN : (Iwasawa.diagonalUnits d)⁻¹ * l * Iwasawa.diagonalUnits d ∈
        B.oppositeUnipotentSubgroup E := by
      have h := (Subgroup.mem_normalizer_iff.1
        (B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup E (inv_mem hlevi)) l).1 hlN
      rwa [inv_inv] at h
    refine ⟨?_, hN⟩
    have e := hinvconj 1 l
    rw [pow_one] at e
    change (Iwasawa.diagonalUnits d)⁻¹ * l * Iwasawa.diagonalUnits d ∈
      principalLevelSubgroup E m a
    rw [e]
    refine diagonalUnits_conj_mem_of_support hϖ _ hlK
      (fun x z => B.coordinateBlock z < B.coordinateBlock x)
      (fun x z h => B.coordinateBlock_lt_of_mem_oppositeUnipotentSubgroup hlN h)
      (fun x z h => B.coordinateBlock_lt_of_mem_oppositeUnipotentSubgroup (inv_mem hlN) h)
      (fun x z h => ?_)
    rw [valuation_ratio_inv, valuation_ratio_pow, pow_one]
    exact mul_le_of_le_one_left' ((hr_lt z x h).trans hϖ1)
  · -- powers of `g` carry each upper radical element into the subgroup
    intro y hyN
    have hentry : ∀ w : GL (Fin (m + 1)) E, w ∈ B.unipotentSubgroup E →
        ∀ x z, ∀ᶠ r in atTop, 𝒱 (((d ^ r) x : E) * (((d ^ r) z)⁻¹ : Eˣ)) *
          𝒱 (w x z - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) x z) ≤ 𝒱 (ϖ : E) ^ a := by
      intro w hw x z
      by_cases hd : w x z - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) x z = 0
      · refine Eventually.of_forall fun r => ?_
        rw [hd, map_zero, mul_zero]
        exact zero_le
      · have hxz := B.coordinateBlock_lt_of_mem_unipotentSubgroup hw hd
        simp_rw [valuation_ratio_pow]
        exact eventually_pow_mul_le hϖ (hr_lt x z hxz) _ a
    have hev : ∀ᶠ r in atTop, ∀ p : Fin (m + 1) × Fin (m + 1),
        𝒱 (((d ^ r) p.1 : E) * (((d ^ r) p.2)⁻¹ : Eˣ)) *
            𝒱 (y p.1 p.2 - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) p.1 p.2) ≤
          𝒱 (ϖ : E) ^ a ∧
        𝒱 (((d ^ r) p.1 : E) * (((d ^ r) p.2)⁻¹ : Eˣ)) *
            𝒱 ((y⁻¹ : GL (Fin (m + 1)) E) p.1 p.2 -
              (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) p.1 p.2) ≤ 𝒱 (ϖ : E) ^ a := by
      rw [eventually_all]
      intro p
      exact (hentry y hyN p.1 p.2).and (hentry y⁻¹ (inv_mem hyN) p.1 p.2)
    obtain ⟨r, hr⟩ := hev.exists
    refine ⟨r, ?_⟩
    change Iwasawa.diagonalUnits d ^ r * y * (Iwasawa.diagonalUnits d ^ r)⁻¹ ∈
      principalLevelSubgroup E m a
    rw [← map_pow]
    exact diagonalUnits_conj_mem_principalLevelSubgroup hϖ (d ^ r) y
      (fun x z => (hr (x, z)).1) (fun x z => (hr (x, z)).2)
  · -- powers of `g⁻¹` contract the lower part uniformly
    intro L
    obtain ⟨a', -, hsub⟩ := exists_pos_principalLevelOpenSubgroup_subset E m L.mem_nhds_one
    refine ⟨a', fun l hl => hsub ?_⟩
    obtain ⟨hlK, hlN⟩ := hl
    change (Iwasawa.diagonalUnits d ^ a')⁻¹ * l * Iwasawa.diagonalUnits d ^ a' ∈
      principalLevelSubgroup E m a'
    rw [hinvconj a' l]
    refine diagonalUnits_conj_mem_of_support hϖ _ hlK
      (fun x z => B.coordinateBlock z < B.coordinateBlock x)
      (fun x z h => B.coordinateBlock_lt_of_mem_oppositeUnipotentSubgroup hlN h)
      (fun x z h => B.coordinateBlock_lt_of_mem_oppositeUnipotentSubgroup (inv_mem hlN) h)
      (fun x z h => ?_)
    rw [valuation_ratio_inv, valuation_ratio_pow]
    calc 𝒱 ((d z : E) * ((d x)⁻¹ : Eˣ)) ^ a' * 𝒱 (ϖ : E) ^ a ≤ 𝒱 (ϖ : E) ^ a' * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (hr_lt z x h) a') (hpow1 a)
      _ = 𝒱 (ϖ : E) ^ a' := mul_one _

end LocalField

/-- Over a nonarchimedean local field `E`, a diagonal matrix `diag(d₀, …, d_m)` whose entry
valuations are constant on each block of `B` and strictly increase from each block to every
later block satisfies the Iwahori factorization and contraction conditions on every positive
principal congruence subgroup, relative to the upper block radical, the block Levi and the
opposite block radical. -/
def DiagonalIwahoriContractionStatement : Prop :=
  ∀ {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {m : ℕ} (B : BlockShape (m + 1)) (d : Fin (m + 1) → Eˣ),
    (∀ x z, B.coordinateBlock x = B.coordinateBlock z →
      ValuativeRel.valuation E (d x : E) = ValuativeRel.valuation E (d z : E)) →
    (∀ x z, B.coordinateBlock x < B.coordinateBlock z →
      ValuativeRel.valuation E (d x : E) < ValuativeRel.valuation E (d z : E)) →
    ∀ a : ℕ, 0 < a →
      IsIwahoriContraction (principalLevelOpenSubgroup E m a) (B.unipotentSubgroup E)
        (B.leviSubgroup E) (B.oppositeUnipotentSubgroup E) (Iwasawa.diagonalUnits d)

/-- Block-ordered diagonal elements contract every positive principal congruence subgroup. -/
theorem diagonalIwahoriContraction : DiagonalIwahoriContractionStatement.{u} :=
  fun B d hblock hlt _ ha => diagonalUnits_isIwahoriContraction B d hblock hlt ha

end Langlands.Jacquet
