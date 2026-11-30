import Langlands.Global.Factors.TwoBlockJacquetHeight
import Langlands.Global.RankinSelberg.RealIwasawa

/-! # Parabolic coordinates for the real two-block Jacquet integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.Global.RankinSelbergGlobal.RealIwasawa

variable {r t : ℕ}

local notation "G" => Langlands.GeneralLinear (r + t + 2) ℝ

/-! ## The modulus -/

theorem normalizedAbs_real (x : ℝ) : normalizedAbs ℝ x = |x| := by
  simp [normalizedAbs]

theorem leviModulus_eq (m : (blockShape r t).Levi ℝ) :
    leviModulus ℝ r t m = |(m (0 : Fin 2)).val.det| ^ (t + 1) /
      |(m (1 : Fin 2)).val.det| ^ (r + 1) := by
  simp only [leviModulus, normalizedAbs_real]

/-! ## Iwasawa coordinates -/

section Iwasawa

variable {n : ℕ}

theorem kpart_eq_of_mul {g b : Langlands.GeneralLinear n ℝ} {k : unitaryCompact ℝ n}
    (hb : IsPosUpper (b : Matrix (Fin n) (Fin n) ℝ)) (hg : b * (k : Langlands.GeneralLinear n ℝ) = g) :
    kpart g = k := by
  apply kpart_eq
  rw [← hg, mul_inv_cancel_right]
  exact hb

theorem bpart_eq_of_mul {g b : Langlands.GeneralLinear n ℝ} {k : unitaryCompact ℝ n}
    (hb : IsPosUpper (b : Matrix (Fin n) (Fin n) ℝ)) (hg : b * (k : Langlands.GeneralLinear n ℝ) = g) :
    bpart g = b := by
  rw [bpart, kpart_eq_of_mul hb hg, ← hg, mul_inv_cancel_right]

theorem kpart_mul_unitary (g : Langlands.GeneralLinear n ℝ) (k : unitaryCompact ℝ n) :
    kpart (g * (k : Langlands.GeneralLinear n ℝ)) = kpart g * k :=
  kpart_eq_of_mul (isPosUpper_bpart g) (by
    rw [Subgroup.coe_mul, ← mul_assoc, bpart_mul_kpart])

theorem bpart_mul_unitary (g : Langlands.GeneralLinear n ℝ) (k : unitaryCompact ℝ n) :
    bpart (g * (k : Langlands.GeneralLinear n ℝ)) = bpart g :=
  bpart_eq_of_mul (k := kpart g * k) (isPosUpper_bpart g) (by
    rw [Subgroup.coe_mul, ← mul_assoc, bpart_mul_kpart])

theorem kpart_upper_mul {h : Langlands.GeneralLinear n ℝ}
    (hh : IsPosUpper (h : Matrix (Fin n) (Fin n) ℝ)) (g : Langlands.GeneralLinear n ℝ) :
    kpart (h * g) = kpart g :=
  kpart_eq_of_mul (b := h * bpart g) (by rw [Units.val_mul]; exact hh.mul (isPosUpper_bpart g))
    (by rw [mul_assoc, bpart_mul_kpart])

theorem bpart_upper_mul {h : Langlands.GeneralLinear n ℝ}
    (hh : IsPosUpper (h : Matrix (Fin n) (Fin n) ℝ)) (g : Langlands.GeneralLinear n ℝ) :
    bpart (h * g) = h * bpart g :=
  bpart_eq_of_mul (k := kpart g) (by rw [Units.val_mul]; exact hh.mul (isPosUpper_bpart g))
    (by rw [mul_assoc, bpart_mul_kpart])

end Iwasawa

/-! ## The Levi coordinate of the Borel factor -/

theorem bpart_mem_parabolic (g : G) : bpart g ∈ (blockShape r t).parabolic ℝ :=
  mem_parabolic_of_isUpperTriangular (isPosUpper_bpart g).1

/-- The Levi component of the upper triangular Iwasawa factor `bpart g`. -/
def leviOf (g : G) : (blockShape r t).Levi ℝ :=
  (blockShape r t).leviProjection ℝ ⟨bpart g, bpart_mem_parabolic g⟩

theorem leviOf_mul_unitary (g : G) (k : unitaryCompact ℝ (r + t + 2)) :
    leviOf (g * (k : G)) = leviOf g := by
  simp only [leviOf, bpart_mul_unitary]

theorem heightPower_eq_leviOf (s : ℂ) (g : G) :
    heightPower ℝ r t s g = Complex.exp (s / ((r + t + 2 : ℕ) : ℂ) *
      (Real.log (leviModulus ℝ r t (leviOf g)) : ℂ)) := by
  have h := heightPower_mul (r := r) (t := t) s ⟨bpart g, bpart_mem_parabolic g⟩ (kpart g).property
  rw [show (⟨bpart g, bpart_mem_parabolic g⟩ : (blockShape r t).parabolic ℝ).val * (kpart g).val = g
    from bpart_mul_kpart g] at h
  exact h

theorem fin_blocks (k : Fin (r + t + 2)) :
    (∃ a : Fin (r + 1), k = (blockShape r t).index (0 : Fin 2) a) ∨
      ∃ b : Fin (t + 1), k = (blockShape r t).index (1 : Fin 2) b := by
  by_cases hk : (k : ℕ) < r + 1
  · exact Or.inl ⟨⟨k, hk⟩, (index_zero_eq _).symm ▸ rfl⟩
  · refine Or.inr ⟨⟨k - (r + 1), by omega⟩, ?_⟩
    rw [index_one_eq]
    exact Fin.ext (by simp only; omega)


theorem index_val_lt_iff (i : Fin (blockShape r t).length) (a b : Fin ((blockShape r t).size i)) :
    (((blockShape r t).index i a : Fin (r + t + 2)) : ℕ) <
        ((blockShape r t).index i b : Fin (r + t + 2)) ↔ a < b := by
  rcases block_cases i with rfl | rfl
  · rw [index_zero_val, index_zero_val]
    exact Iff.rfl
  · rw [index_one_val, index_one_val]
    change _ ↔ (a : ℕ) < b
    omega

theorem index_val_lt_of_lt {i j : Fin (blockShape r t).length} (hij : i < j)
    (a : Fin ((blockShape r t).size i)) (b : Fin ((blockShape r t).size j)) :
    (((blockShape r t).index i a : Fin (r + t + 2)) : ℕ) <
        ((blockShape r t).index j b : Fin (r + t + 2)) := by
  rcases block_cases i with rfl | rfl <;> rcases block_cases j with rfl | rfl
  · exact absurd hij (lt_irrefl _)
  · rw [index_zero_val, index_one_val]
    have : (a : ℕ) < r + 1 := a.isLt
    omega
  · exact absurd hij (by change ¬ (1 : ℕ) < 0; omega)
  · exact absurd hij (lt_irrefl _)

theorem index_surjective (k : Fin (r + t + 2)) :
    ∃ (i : Fin (blockShape r t).length) (a : Fin ((blockShape r t).size i)),
      k = (blockShape r t).index i a := by
  obtain ⟨⟨i, a⟩, h⟩ := (blockShape r t).indexEquiv.surjective k
  exact ⟨i, a, h.symm⟩

/-- Block diagonal matrices with upper triangular positive diagonal blocks are upper triangular with
positive diagonal. -/
theorem isPosUpper_leviEmbedding (m : (blockShape r t).Levi ℝ)
    (hm : ∀ i, IsPosUpper ((m i : Langlands.GeneralLinear _ ℝ) :
      Matrix (Fin ((blockShape r t).size i)) (Fin ((blockShape r t).size i)) ℝ)) :
    IsPosUpper (((blockShape r t).leviEmbedding ℝ m : G) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) := by
  refine ⟨fun p q hpq => ?_, fun p => ?_⟩
  · obtain ⟨i, a, rfl⟩ := index_surjective (r := r) (t := t) p
    obtain ⟨j, b, rfl⟩ := index_surjective (r := r) (t := t) q
    by_cases hij : i = j
    · subst hij
      rw [BlockShape.leviEmbedding_apply_same]
      exact (hm i).1 ((index_val_lt_iff i b a).mp hpq)
    · exact BlockShape.leviEmbedding_apply_ne _ _ m a b hij
  · obtain ⟨i, a, rfl⟩ := index_surjective (r := r) (t := t) p
    rw [BlockShape.leviEmbedding_apply_same]
    exact (hm i).2 a

/-- Block diagonal matrices with orthogonal blocks are orthogonal. -/
theorem leviEmbedding_mem_unitaryCompact (m : (blockShape r t).Levi ℝ)
    (hm : ∀ i, m i ∈ unitaryCompact ℝ ((blockShape r t).size i)) :
    (blockShape r t).leviEmbedding ℝ m ∈ unitaryCompact ℝ (r + t + 2) := by
  rw [mem_unitaryCompact_iff]
  have hm' : ∀ i, star ((m i : Langlands.GeneralLinear _ ℝ) :
      Matrix (Fin ((blockShape r t).size i)) (Fin ((blockShape r t).size i)) ℝ) *
      (m i : Matrix _ _ ℝ) = 1 := fun i => (mem_unitaryCompact_iff ℝ _ (m i)).mp (hm i)
  change star (Matrix.reindex (blockShape r t).indexEquiv (blockShape r t).indexEquiv
      (Matrix.blockDiagonal' fun i => (m i : Matrix _ _ ℝ))) *
    Matrix.reindex (blockShape r t).indexEquiv (blockShape r t).indexEquiv
      (Matrix.blockDiagonal' fun i => (m i : Matrix _ _ ℝ)) = 1
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal'_conjTranspose,
    ← Matrix.blockDiagonal'_mul]
  simp only [← Matrix.star_eq_conjTranspose, hm']
  rw [show (fun k => (1 : Matrix (Fin ((blockShape r t).size k)) (Fin ((blockShape r t).size k)) ℝ))
    = 1 from rfl, Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]


theorem isPosUpper_of_mem_unipotentSubgroup {v : G} (hv : v ∈ (blockShape r t).unipotentSubgroup ℝ) :
    IsPosUpper ((v : G) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) := by
  obtain ⟨hp, hd⟩ := (BlockShape.mem_unipotentSubgroup_iff _ _ v).mp hv
  refine ⟨fun p q hpq => ?_, fun p => ?_⟩
  · obtain ⟨i, a, rfl⟩ := index_surjective (r := r) (t := t) p
    obtain ⟨j, b, rfl⟩ := index_surjective (r := r) (t := t) q
    by_cases hij : i = j
    · subst hij
      rw [hd]
      refine ite_eq_right_iff.mpr fun hab => ?_
      subst hab
      exact absurd hpq (lt_irrefl _)
    · rcases lt_or_gt_of_ne hij with h | h
      · exact absurd hpq (not_lt.mpr (index_val_lt_of_lt h a b).le)
      · exact (BlockShape.mem_parabolic_iff _ _ v).mp hp i j a b h
  · obtain ⟨i, a, rfl⟩ := index_surjective (r := r) (t := t) p
    rw [hd]
    simp

theorem leviOf_unipotent_mul {v : G} (hv : v ∈ (blockShape r t).unipotentSubgroup ℝ) (g : G) :
    leviOf (v * g) = leviOf g := by
  have hb := bpart_upper_mul (isPosUpper_of_mem_unipotentSubgroup hv) g
  obtain ⟨hvP, -⟩ := (BlockShape.mem_unipotentSubgroup_iff _ _ v).mp hv
  have hunip : (blockShape r t).leviProjection ℝ ⟨v, hvP⟩ = 1 := by
    obtain ⟨u, hu, huv⟩ := hv
    have : (⟨v, hvP⟩ : (blockShape r t).parabolic ℝ) = u := Subtype.ext huv.symm
    rw [this]
    exact hu
  unfold leviOf
  have he : (⟨bpart (v * g), bpart_mem_parabolic (v * g)⟩ : (blockShape r t).parabolic ℝ) =
      ⟨v, hvP⟩ * ⟨bpart g, bpart_mem_parabolic g⟩ := Subtype.ext hb
  rw [he, map_mul, hunip, one_mul]

/-- The blockwise upper triangular Iwasawa factor of a Levi element. -/
def leviBpart (m : (blockShape r t).Levi ℝ) : (blockShape r t).Levi ℝ := fun i => bpart (m i)

/-- The blockwise orthogonal Iwasawa factor of a Levi element. -/
def leviKpart (m : (blockShape r t).Levi ℝ) : (blockShape r t).Levi ℝ := fun i => (kpart (m i)).val

theorem leviBpart_mul_leviKpart (m : (blockShape r t).Levi ℝ) :
    leviBpart m * leviKpart m = m := by
  funext i
  exact bpart_mul_kpart (m i)

theorem leviKpart_mem (m : (blockShape r t).Levi ℝ) :
    (blockShape r t).leviEmbedding ℝ (leviKpart m) ∈ unitaryCompact ℝ (r + t + 2) :=
  leviEmbedding_mem_unitaryCompact _ fun i => (kpart (m i)).property

theorem isPosUpper_leviBpart (m : (blockShape r t).Levi ℝ) :
    IsPosUpper (((blockShape r t).leviEmbedding ℝ (leviBpart m) : G) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) :=
  isPosUpper_leviEmbedding _ fun i => isPosUpper_bpart (m i)

theorem leviEmbedding_mul_eq (m : (blockShape r t).Levi ℝ) (k : unitaryCompact ℝ (r + t + 2)) :
    (blockShape r t).leviEmbedding ℝ m * (k : G) =
      (blockShape r t).leviEmbedding ℝ (leviBpart m) *
        ((⟨_, leviKpart_mem m⟩ * k : unitaryCompact ℝ (r + t + 2)) : G) := by
  rw [Subgroup.coe_mul, ← mul_assoc, ← map_mul, leviBpart_mul_leviKpart]

theorem bpart_leviEmbedding_mul (m : (blockShape r t).Levi ℝ) (k : unitaryCompact ℝ (r + t + 2)) :
    bpart ((blockShape r t).leviEmbedding ℝ m * (k : G)) =
      (blockShape r t).leviEmbedding ℝ (leviBpart m) :=
  bpart_eq_of_mul (isPosUpper_leviBpart m) (leviEmbedding_mul_eq m k).symm

theorem kpart_leviEmbedding_mul (m : (blockShape r t).Levi ℝ) (k : unitaryCompact ℝ (r + t + 2)) :
    kpart ((blockShape r t).leviEmbedding ℝ m * (k : G)) = ⟨_, leviKpart_mem m⟩ * k :=
  kpart_eq_of_mul (isPosUpper_leviBpart m) (leviEmbedding_mul_eq m k).symm

theorem leviOf_leviEmbedding_mul (m : (blockShape r t).Levi ℝ) (k : unitaryCompact ℝ (r + t + 2)) :
    leviOf ((blockShape r t).leviEmbedding ℝ m * (k : G)) = leviBpart m := by
  unfold leviOf
  have he : (⟨bpart ((blockShape r t).leviEmbedding ℝ m * (k : G)), bpart_mem_parabolic _⟩ :
      (blockShape r t).parabolic ℝ) = (blockShape r t).leviInParabolic ℝ (leviBpart m) :=
    Subtype.ext (bpart_leviEmbedding_mul m k)
  rw [he, BlockShape.leviProjection_section]

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
