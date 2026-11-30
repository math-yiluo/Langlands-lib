import Langlands.Global.Factors.RealTwoBlockJacquetGeometry
import Langlands.Global.Factors.RealTwoBlockJacquetLevi

/-! # The two-block induced section of an orthogonal compact profile -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles RealIwasawa PrincipalSeriesExtension GramFormula

variable {r t : ℕ}

local notation "G" => Langlands.GeneralLinear (r + t + 2) ℝ
local notation "UN" => Matrix.unitaryGroup (Fin (r + t + 2)) ℝ
local notation "U₁" => Matrix.unitaryGroup (Fin (r + 1)) ℝ
local notation "U₂" => Matrix.unitaryGroup (Fin (t + 1)) ℝ

/-! ## Levi pairs -/

/-- The Levi element with blocks `g₁` and `g₂`. -/
def leviPair (g₁ : Langlands.GeneralLinear (r + 1) ℝ) (g₂ : Langlands.GeneralLinear (t + 1) ℝ) :
    (blockShape r t).Levi ℝ :=
  (Shahidi.twoBlockLeviEquiv (Nat.succ_pos r) (Nat.succ_pos t) ℝ).symm (g₁, g₂)

@[simp] theorem leviPair_zero (g₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (g₂ : Langlands.GeneralLinear (t + 1) ℝ) : leviPair g₁ g₂ (0 : Fin 2) = g₁ := rfl

@[simp] theorem leviPair_one (g₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (g₂ : Langlands.GeneralLinear (t + 1) ℝ) : leviPair g₁ g₂ (1 : Fin 2) = g₂ := rfl

theorem leviPair_eta (m : (blockShape r t).Levi ℝ) :
    leviPair (m (0 : Fin 2)) (m (1 : Fin 2)) = m := by
  funext i
  rcases block_cases i with rfl | rfl <;> rfl

theorem leviPair_mul (g₁ h₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (g₂ h₂ : Langlands.GeneralLinear (t + 1) ℝ) :
    leviPair (g₁ * h₁) (g₂ * h₂) = leviPair g₁ g₂ * leviPair h₁ h₂ := by
  funext i
  rcases block_cases i with rfl | rfl <;> rfl

theorem leviEmbedding_entry_zero (m : (blockShape r t).Levi ℝ) (a a' : Fin (r + 1)) :
    ((blockShape r t).leviEmbedding ℝ m : G)
      ((blockShape r t).index (0 : Fin 2) a) ((blockShape r t).index (0 : Fin 2) a') =
      (m (0 : Fin 2)) a a' := by
  rw [BlockShape.leviEmbedding_apply_same]

theorem leviEmbedding_entry_one (m : (blockShape r t).Levi ℝ) (b b' : Fin (t + 1)) :
    ((blockShape r t).leviEmbedding ℝ m : G)
      ((blockShape r t).index (1 : Fin 2) b) ((blockShape r t).index (1 : Fin 2) b') =
      (m (1 : Fin 2)) b b' := by
  rw [BlockShape.leviEmbedding_apply_same]

theorem leviEmbedding_entry_zero_one (m : (blockShape r t).Levi ℝ) (a : Fin (r + 1))
    (b : Fin (t + 1)) :
    ((blockShape r t).leviEmbedding ℝ m : G)
      ((blockShape r t).index (0 : Fin 2) a) ((blockShape r t).index (1 : Fin 2) b) = 0 :=
  BlockShape.leviEmbedding_apply_ne (blockShape r t) ℝ m (i := (0 : Fin 2)) (j := (1 : Fin 2)) a b
    (fun h => absurd (congrArg Fin.val h) (by change (0 : ℕ) ≠ 1; omega))

theorem leviEmbedding_entry_one_zero (m : (blockShape r t).Levi ℝ) (b : Fin (t + 1))
    (a : Fin (r + 1)) :
    ((blockShape r t).leviEmbedding ℝ m : G)
      ((blockShape r t).index (1 : Fin 2) b) ((blockShape r t).index (0 : Fin 2) a) = 0 :=
  BlockShape.leviEmbedding_apply_ne (blockShape r t) ℝ m (i := (1 : Fin 2)) (j := (0 : Fin 2)) b a
    (fun h => absurd (congrArg Fin.val h) (by change (1 : ℕ) ≠ 0; omega))

theorem continuous_leviPair :
    Continuous (fun g : Langlands.GeneralLinear (r + 1) ℝ × Langlands.GeneralLinear (t + 1) ℝ =>
      leviPair g.1 g.2) := by
  apply continuous_pi
  intro i
  rcases block_cases i with rfl | rfl
  · exact continuous_fst
  · exact continuous_snd

/-! ## The compact Levi subgroup -/

theorem leviPair_unitary_mem (κ : U₁ × U₂) :
    (blockShape r t).leviEmbedding ℝ (leviPair (Unitary.toUnits κ.1) (Unitary.toUnits κ.2)) ∈
      unitaryCompact ℝ (r + t + 2) := by
  apply leviEmbedding_mem_unitaryCompact
  intro i
  rcases block_cases i with rfl | rfl
  · exact κ.1.property
  · exact κ.2.property

/-- The block diagonal embedding `O(r+1) × O(t+1) → O(r+t+2)`. -/
def compactLevi (κ : U₁ × U₂) : UN :=
  ⟨(((blockShape r t).leviEmbedding ℝ (leviPair (Unitary.toUnits κ.1) (Unitary.toUnits κ.2)) : G) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ), leviPair_unitary_mem κ⟩

theorem toUnits_compactLevi (κ : U₁ × U₂) :
    Unitary.toUnits (compactLevi κ) =
      (blockShape r t).leviEmbedding ℝ (leviPair (Unitary.toUnits κ.1) (Unitary.toUnits κ.2)) :=
  Units.ext rfl

theorem compactLevi_mul (κ κ' : U₁ × U₂) : compactLevi (κ * κ') = compactLevi κ * compactLevi κ' := by
  apply Subtype.ext
  change (((blockShape r t).leviEmbedding ℝ (leviPair (Unitary.toUnits (κ.1 * κ'.1))
      (Unitary.toUnits (κ.2 * κ'.2))) : G) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) =
    (((blockShape r t).leviEmbedding ℝ (leviPair (Unitary.toUnits κ.1) (Unitary.toUnits κ.2)) *
      (blockShape r t).leviEmbedding ℝ (leviPair (Unitary.toUnits κ'.1) (Unitary.toUnits κ'.2)) : G) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ)
  rw [map_mul, map_mul, leviPair_mul, map_mul]

theorem continuous_compactLevi : Continuous (compactLevi (r := r) (t := t)) := by
  apply Continuous.subtype_mk
  have h : Continuous fun κ : U₁ × U₂ =>
      (blockShape r t).leviEmbedding ℝ (leviPair (Unitary.toUnits κ.1) (Unitary.toUnits κ.2)) :=
    ((blockShape r t).leviEmbeddingContinuous ℝ).continuous.comp
      (continuous_leviPair.comp ((continuous_unitary_toUnits.comp continuous_fst).prodMk
        (continuous_unitary_toUnits.comp continuous_snd)))
  exact Units.continuous_val.comp h

/-- The function `κ ↦ φ(κ k)` on the compact Levi subgroup. -/
def profileSlice (φ : UN → ℂ) (k : UN) (κ : U₁ × U₂) : ℂ := φ (compactLevi κ * k)


/-! ## Concatenated block data -/

/-- Concatenation of data on the two blocks. -/
def blockCat {α : Type*} (f₁ : Fin (r + 1) → α) (f₂ : Fin (t + 1) → α) (k : Fin (r + t + 2)) : α :=
  if h : (k : ℕ) < r + 1 then f₁ ⟨k, h⟩ else f₂ ⟨k - (r + 1), by omega⟩

@[simp] theorem blockCat_index_zero {α : Type*} (f₁ : Fin (r + 1) → α) (f₂ : Fin (t + 1) → α)
    (a : Fin (r + 1)) : blockCat f₁ f₂ ((blockShape r t).index (0 : Fin 2) a) = f₁ a := by
  unfold blockCat
  split_ifs with h
  · congr 1
    exact Fin.ext (index_zero_val a)
  · exact absurd (by rw [index_zero_val]; exact a.isLt) h

@[simp] theorem blockCat_index_one {α : Type*} (f₁ : Fin (r + 1) → α) (f₂ : Fin (t + 1) → α)
    (b : Fin (t + 1)) : blockCat f₁ f₂ ((blockShape r t).index (1 : Fin 2) b) = f₂ b := by
  unfold blockCat
  split_ifs with h
  · rw [index_one_val] at h
    omega
  · congr 1
    apply Fin.ext
    simp only [index_one_val]
    omega

theorem prod_blocks {M : Type*} [CommMonoid M] (f : Fin (r + t + 2) → M) :
    ∏ k, f k = (∏ a : Fin (r + 1), f ((blockShape r t).index (0 : Fin 2) a)) *
      ∏ b : Fin (t + 1), f ((blockShape r t).index (1 : Fin 2) b) := by
  have h : r + 1 + (t + 1) = r + t + 2 := by omega
  rw [← (finCongr h).prod_comp, Fin.prod_univ_add]
  congr 1
  refine Finset.prod_congr rfl fun a _ => congrArg f ?_
  exact Fin.ext (by simp [index_zero_val])

theorem index_zero_ne_index_one (a : Fin (r + 1)) (b : Fin (t + 1)) :
    (blockShape r t).index (0 : Fin 2) a ≠ (blockShape r t).index (1 : Fin 2) b := by
  intro h
  have := congrArg Fin.val h
  rw [index_zero_val, index_one_val] at this
  omega

theorem compactLevi_signDiagonal_left (d : Fin (r + 1) → ℝ) :
    compactLevi (signDiagonal d, (1 : U₂)) = signDiagonal (blockCat d fun _ => 1) := by
  apply Subtype.ext
  ext p q
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := fin_blocks (r := r) (t := t) p <;>
    obtain ⟨a', rfl⟩ | ⟨b', rfl⟩ := fin_blocks (r := r) (t := t) q
  · change ((blockShape r t).leviEmbedding ℝ _ : G) _ _ = _
    rw [leviEmbedding_entry_zero]
    change (Matrix.diagonal fun i => signReal (d i)) a a' =
      (Matrix.diagonal fun i => signReal (blockCat d (fun _ => (1 : ℝ)) i)) _ _
    simp only [Matrix.diagonal_apply, ((blockShape r t).index (0 : Fin 2)).injective.eq_iff,
      blockCat_index_zero]
  · change ((blockShape r t).leviEmbedding ℝ _ : G) _ _ = _
    rw [leviEmbedding_entry_zero_one]
    change (0 : ℝ) = (Matrix.diagonal fun i => signReal (blockCat d (fun _ => (1 : ℝ)) i)) _ _
    rw [Matrix.diagonal_apply_ne _ (index_zero_ne_index_one a b')]
  · change ((blockShape r t).leviEmbedding ℝ _ : G) _ _ = _
    rw [leviEmbedding_entry_one_zero]
    change (0 : ℝ) = (Matrix.diagonal fun i => signReal (blockCat d (fun _ => (1 : ℝ)) i)) _ _
    rw [Matrix.diagonal_apply_ne _ (index_zero_ne_index_one a' b).symm]
  · change ((blockShape r t).leviEmbedding ℝ _ : G) _ _ = _
    rw [leviEmbedding_entry_one]
    change (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ) b b' =
      (Matrix.diagonal fun i => signReal (blockCat d (fun _ => (1 : ℝ)) i)) _ _
    simp only [Matrix.diagonal_apply, ((blockShape r t).index (1 : Fin 2)).injective.eq_iff,
      blockCat_index_one, Matrix.one_apply, signReal, zero_lt_one, ite_true]

theorem compactLevi_signDiagonal_right (d : Fin (t + 1) → ℝ) :
    compactLevi ((1 : U₁), signDiagonal d) = signDiagonal (blockCat (fun _ => 1) d) := by
  apply Subtype.ext
  ext p q
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := fin_blocks (r := r) (t := t) p <;>
    obtain ⟨a', rfl⟩ | ⟨b', rfl⟩ := fin_blocks (r := r) (t := t) q
  · change ((blockShape r t).leviEmbedding ℝ _ : G) _ _ = _
    rw [leviEmbedding_entry_zero]
    change (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) a a' =
      (Matrix.diagonal fun i => signReal (blockCat (fun _ => (1 : ℝ)) d i)) _ _
    simp only [Matrix.diagonal_apply, ((blockShape r t).index (0 : Fin 2)).injective.eq_iff,
      blockCat_index_zero, Matrix.one_apply, signReal, zero_lt_one, ite_true]
  · change ((blockShape r t).leviEmbedding ℝ _ : G) _ _ = _
    rw [leviEmbedding_entry_zero_one]
    change (0 : ℝ) = (Matrix.diagonal fun i => signReal (blockCat (fun _ => (1 : ℝ)) d i)) _ _
    rw [Matrix.diagonal_apply_ne _ (index_zero_ne_index_one a b')]
  · change ((blockShape r t).leviEmbedding ℝ _ : G) _ _ = _
    rw [leviEmbedding_entry_one_zero]
    change (0 : ℝ) = (Matrix.diagonal fun i => signReal (blockCat (fun _ => (1 : ℝ)) d i)) _ _
    rw [Matrix.diagonal_apply_ne _ (index_zero_ne_index_one a' b).symm]
  · change ((blockShape r t).leviEmbedding ℝ _ : G) _ _ = _
    rw [leviEmbedding_entry_one]
    change (Matrix.diagonal fun i => signReal (d i)) b b' =
      (Matrix.diagonal fun i => signReal (blockCat (fun _ => (1 : ℝ)) d i)) _ _
    simp only [Matrix.diagonal_apply, ((blockShape r t).index (1 : Fin 2)).injective.eq_iff,
      blockCat_index_one]


/-! ## Slices of orthogonal profiles are Levi profiles -/

theorem signDiagonal_blockCat_units_left (a : Fin (r + 1) → ℝˣ) :
    signDiagonal (fun i => ((blockCat (r := r) (t := t) a (fun _ => (1 : ℝˣ)) i : ℝˣ) : ℝ)) =
      signDiagonal (blockCat (r := r) (t := t) (fun i => (a i : ℝ)) fun _ => 1) := by
  congr 1
  funext k
  unfold blockCat
  split_ifs <;> simp

theorem signDiagonal_blockCat_units_right (a : Fin (t + 1) → ℝˣ) :
    signDiagonal (fun i => ((blockCat (r := r) (t := t) (fun _ => (1 : ℝˣ)) a i : ℝˣ) : ℝ)) =
      signDiagonal (blockCat (r := r) (t := t) (fun _ => 1) fun i => (a i : ℝ)) := by
  congr 1
  funext k
  unfold blockCat
  split_ifs <;> simp

theorem sign_prod_blockCat_left (p₁ : Fin (r + 1) → Fin 2) (p₂ : Fin (t + 1) → Fin 2)
    (a : Fin (r + 1) → ℝˣ) :
    (∏ i : Fin (r + t + 2), ((signReal ((blockCat a (fun _ => (1 : ℝˣ)) i : ℝˣ) : ℝ) : ℝ) : ℂ) ^
        (blockCat p₁ p₂ i).val) =
      ∏ i : Fin (r + 1), ((signReal (a i : ℝ) : ℝ) : ℂ) ^ (p₁ i).val := by
  rw [prod_blocks]
  simp only [blockCat_index_zero, blockCat_index_one, Units.val_one, signReal, zero_lt_one,
    ite_true, Complex.ofReal_one, one_pow, Finset.prod_const_one, mul_one]

theorem sign_prod_blockCat_right (p₁ : Fin (r + 1) → Fin 2) (p₂ : Fin (t + 1) → Fin 2)
    (a : Fin (t + 1) → ℝˣ) :
    (∏ i : Fin (r + t + 2), ((signReal ((blockCat (fun _ => (1 : ℝˣ)) a i : ℝˣ) : ℝ) : ℝ) : ℂ) ^
        (blockCat p₁ p₂ i).val) =
      ∏ i : Fin (t + 1), ((signReal (a i : ℝ) : ℝ) : ℂ) ^ (p₂ i).val := by
  rw [prod_blocks]
  simp only [blockCat_index_zero, blockCat_index_one, Units.val_one, signReal, zero_lt_one,
    ite_true, Complex.ofReal_one, one_pow, Finset.prod_const_one, one_mul]

variable {p₁ : Fin (r + 1) → Fin 2} {p₂ : Fin (t + 1) → Fin 2}

theorem finiteDimensional_slices {X : Type*} {φ : UN → ℂ}
    (hφ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : UN => fun x : UN => φ (x * k))))
    (c : X → UN) {ι : Type*} (g : ι → UN) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i : ι => fun x : X => φ (c x * g i))) := by
  apply Submodule.finiteDimensional_of_le
    (S₂ := (Submodule.span ℂ (Set.range fun k : UN => fun x : UN => φ (x * k))).map
      (LinearMap.funLeft ℂ ℂ c))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨g i, rfl⟩, rfl⟩

theorem isLeviProfile_profileSlice {φ : UN → ℂ} (hφ : IsCompactProfile (blockCat p₁ p₂) φ)
    (k : UN) : IsLeviProfile p₁ p₂ (profileSlice φ k) where
  left κ₂ := by
    refine ⟨hφ.1.comp ((continuous_compactLevi.comp (continuous_id.prodMk continuous_const)).mul
      continuous_const), ?_, fun a κ₁ => ?_⟩
    · have h := finiteDimensional_slices hφ.2.1 (fun x : U₁ => compactLevi (x, κ₂))
        (fun κ : U₁ => compactLevi (κ, (1 : U₂)) * k)
      have hfun : (fun κ : U₁ => fun x : U₁ => φ (compactLevi (x * κ, κ₂) * k)) =
          fun κ : U₁ => fun x : U₁ => φ (compactLevi (x, κ₂) * (compactLevi (κ, (1 : U₂)) * k)) := by
        funext κ x
        rw [← mul_assoc, ← compactLevi_mul, Prod.mk_mul_mk, mul_one]
      change FiniteDimensional ℂ (Submodule.span ℂ (Set.range
        (fun κ : U₁ => fun x : U₁ => φ (compactLevi (x * κ, κ₂) * k))))
      rw [hfun]
      exact h
    · change φ (compactLevi (signDiagonal (fun i => (a i : ℝ)) * κ₁, κ₂) * k) =
        _ * φ (compactLevi (κ₁, κ₂) * k)
      have he : compactLevi (signDiagonal (fun i => (a i : ℝ)) * κ₁, κ₂) =
          signDiagonal (fun i => ((blockCat a (fun _ => (1 : ℝˣ)) i : ℝˣ) : ℝ)) *
            compactLevi (κ₁, κ₂) := by
        rw [signDiagonal_blockCat_units_left, ← compactLevi_signDiagonal_left, ← compactLevi_mul,
          Prod.mk_mul_mk, one_mul]
      rw [he, mul_assoc, hφ.2.2, sign_prod_blockCat_left]
  right κ₁ := by
    refine ⟨hφ.1.comp ((continuous_compactLevi.comp (continuous_const.prodMk continuous_id)).mul
      continuous_const), ?_, fun a κ₂ => ?_⟩
    · have h := finiteDimensional_slices hφ.2.1 (fun x : U₂ => compactLevi (κ₁, x))
        (fun κ : U₂ => compactLevi ((1 : U₁), κ) * k)
      have hfun : (fun κ : U₂ => fun x : U₂ => φ (compactLevi (κ₁, x * κ) * k)) =
          fun κ : U₂ => fun x : U₂ => φ (compactLevi (κ₁, x) * (compactLevi ((1 : U₁), κ) * k)) := by
        funext κ x
        rw [← mul_assoc, ← compactLevi_mul, Prod.mk_mul_mk, mul_one]
      change FiniteDimensional ℂ (Submodule.span ℂ (Set.range
        (fun κ : U₂ => fun x : U₂ => φ (compactLevi (κ₁, x * κ) * k))))
      rw [hfun]
      exact h
    · change φ (compactLevi (κ₁, signDiagonal (fun i => (a i : ℝ)) * κ₂) * k) =
        _ * φ (compactLevi (κ₁, κ₂) * k)
      have he : compactLevi (κ₁, signDiagonal (fun i => (a i : ℝ)) * κ₂) =
          signDiagonal (fun i => ((blockCat (fun _ => (1 : ℝˣ)) a i : ℝˣ) : ℝ)) *
            compactLevi (κ₁, κ₂) := by
        rw [signDiagonal_blockCat_units_right, ← compactLevi_signDiagonal_right, ← compactLevi_mul,
          Prod.mk_mul_mk, one_mul]
      rw [he, mul_assoc, hφ.2.2, sign_prod_blockCat_right]
  finite := by
    have h := finiteDimensional_slices hφ.2.1 (fun x : U₂ => compactLevi ((1 : U₁), x))
      (fun κ : U₁ => compactLevi (κ, (1 : U₂)) * k)
    have hfun : (fun κ₁ : U₁ => fun x : U₂ => φ (compactLevi (κ₁, x) * k)) =
        fun κ₁ : U₁ => fun x : U₂ => φ (compactLevi ((1 : U₁), x) * (compactLevi (κ₁, (1 : U₂)) * k)) := by
      funext κ₁ x
      rw [← mul_assoc, ← compactLevi_mul, Prod.mk_mul_mk, one_mul, mul_one]
    change FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun κ₁ : U₁ => fun x : U₂ => φ (compactLevi (κ₁, x) * k))))
    rw [hfun]
    exact h


/-! ## The section -/

/-- The orthogonal Iwasawa factor as an element of the matrix orthogonal group. -/
def kpartU {n : ℕ} (g : Langlands.GeneralLinear n ℝ) : Matrix.unitaryGroup (Fin n) ℝ :=
  ⟨((kpart g : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ), (kpart g).property⟩

theorem toUnits_kpartU {n : ℕ} (g : Langlands.GeneralLinear n ℝ) :
    Unitary.toUnits (kpartU g) = (kpart g : Langlands.GeneralLinear n ℝ) := Units.ext rfl

/-- The scalar induced section attached to an orthogonal compact profile `φ`: at `g = b k`, the
half modulus of the Levi part of `b` times the Levi coefficient of the profile `κ ↦ φ(κ k)`. -/
def twoBlockSection (a : ℝˣ) (p₁ : Fin (r + 1) → Fin 2) (p₂ : Fin (t + 1) → Fin 2)
    (z₁ : Fin (r + 1) → ℂ) (z₂ : Fin (t + 1) → ℂ) (φ : UN → ℂ) (g : G) : ℂ :=
  ((Real.sqrt (leviModulus ℝ r t (leviOf g)) : ℝ) : ℂ) *
    leviMap a p₁ p₂ z₁ z₂ (profileSlice φ (kpartU g)) (leviOf g (0 : Fin 2)) (leviOf g (1 : Fin 2))

variable {a : ℝˣ} {z₁ : Fin (r + 1) → ℂ} {z₂ : Fin (t + 1) → ℂ}

theorem twoBlockSection_unipotent_mul (φ : UN → ℂ) {v : G}
    (hv : v ∈ (blockShape r t).unipotentSubgroup ℝ) (g : G) :
    twoBlockSection a p₁ p₂ z₁ z₂ φ (v * g) = twoBlockSection a p₁ p₂ z₁ z₂ φ g := by
  have hk : kpartU (v * g) = kpartU g := by
    apply Subtype.ext
    change ((kpart (v * g) : G) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) = _
    rw [kpart_upper_mul (isPosUpper_of_mem_unipotentSubgroup hv) g]
    rfl
  simp only [twoBlockSection, hk, leviOf_unipotent_mul hv]

theorem kpartU_mul_unitary (g : G) (k : UN) :
    kpartU (g * Unitary.toUnits k) = kpartU g * k := by
  apply Subtype.ext
  change ((kpart (g * ((⟨Unitary.toUnits k, k.property⟩ : unitaryCompact ℝ (r + t + 2)) : G)) : G) :
    Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) = _
  rw [kpart_mul_unitary]
  rfl

theorem twoBlockSection_mul_unitary (φ : UN → ℂ) (g : G) (k : UN) :
    twoBlockSection a p₁ p₂ z₁ z₂ φ (g * Unitary.toUnits k) =
      twoBlockSection a p₁ p₂ z₁ z₂ (fun x => φ (x * k)) g := by
  have hl : leviOf (g * Unitary.toUnits k) = leviOf g :=
    leviOf_mul_unitary g ⟨Unitary.toUnits k, k.property⟩
  have hp : profileSlice φ (kpartU (g * Unitary.toUnits k)) =
      profileSlice (fun x => φ (x * k)) (kpartU g) := by
    funext κ
    simp only [profileSlice, kpartU_mul_unitary, mul_assoc]
  simp only [twoBlockSection, hl, hp]

theorem leviPair_kpart (m : (blockShape r t).Levi ℝ) :
    leviPair (Unitary.toUnits (kpartU (m (0 : Fin 2)))) (Unitary.toUnits (kpartU (m (1 : Fin 2)))) =
      leviKpart m := by
  funext i
  rcases block_cases i with rfl | rfl <;> exact Units.ext rfl

theorem kpartU_leviEmbedding_mul (m : (blockShape r t).Levi ℝ) (k : UN) :
    kpartU ((blockShape r t).leviEmbedding ℝ m * Unitary.toUnits k) =
      compactLevi (kpartU (m (0 : Fin 2)), kpartU (m (1 : Fin 2))) * k := by
  apply Subtype.ext
  change ((kpart ((blockShape r t).leviEmbedding ℝ m *
      ((⟨Unitary.toUnits k, k.property⟩ : unitaryCompact ℝ (r + t + 2)) : G)) : G) :
    Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) = _
  rw [kpart_leviEmbedding_mul]
  change (((blockShape r t).leviEmbedding ℝ (leviKpart m) * Unitary.toUnits k : G) :
    Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) = _
  rw [← leviPair_kpart]
  rfl

theorem leviModulus_leviBpart (m : (blockShape r t).Levi ℝ) :
    leviModulus ℝ r t (leviBpart m) = leviModulus ℝ r t m := by
  have h1 : leviModulus ℝ r t (leviKpart m) = 1 := by
    have h := leviModulus_eq_one_of_mem_unitaryCompact ((blockShape r t).leviInParabolic ℝ (leviKpart m))
      (leviKpart_mem m)
    rwa [BlockShape.leviProjection_section] at h
  conv_rhs => rw [← leviBpart_mul_leviKpart m]
  rw [leviModulus_mul, h1, mul_one]

/-- The normalized slices of the section are the Levi coefficients of the slices of the profile. -/
theorem normalizedSlice_twoBlockSection {φ : UN → ℂ} (hφ : IsCompactProfile (blockCat p₁ p₂) φ)
    (k : UN) (m : (blockShape r t).Levi ℝ) :
    normalizedSlice ℝ r t (twoBlockSection a p₁ p₂ z₁ z₂ φ) (Unitary.toUnits k) m =
      leviMap a p₁ p₂ z₁ z₂ (profileSlice φ k) (m (0 : Fin 2)) (m (1 : Fin 2)) := by
  have hlevi := leviOf_leviEmbedding_mul m ⟨Unitary.toUnits k, k.property⟩
  have hk := kpartU_leviEmbedding_mul m k
  have hp : profileSlice φ (compactLevi (kpartU (m (0 : Fin 2)), kpartU (m (1 : Fin 2))) * k) =
      fun κ => profileSlice φ k (κ.1 * (kpartU (m (0 : Fin 2)) : U₁),
        κ.2 * (kpartU (m (1 : Fin 2)) : U₂)) := by
    funext κ
    simp only [profileSlice, ← mul_assoc, ← compactLevi_mul]
    rfl
  have hδ : 0 < leviModulus ℝ r t m := leviModulus_pos m
  unfold normalizedSlice twoBlockSection
  change ((Real.sqrt (leviModulus ℝ r t m))⁻¹ : ℝ) *
      (((Real.sqrt (leviModulus ℝ r t (leviOf ((blockShape r t).leviEmbedding ℝ m *
        ((⟨Unitary.toUnits k, k.property⟩ : unitaryCompact ℝ (r + t + 2)) : G)))) : ℝ) : ℂ) *
      leviMap a p₁ p₂ z₁ z₂ (profileSlice φ (kpartU ((blockShape r t).leviEmbedding ℝ m *
        Unitary.toUnits k))) _ _) = _
  rw [hlevi, hk, hp, leviMap_translate (isLeviProfile_profileSlice hφ k),
    leviModulus_leviBpart]
  have h0 : leviBpart m (0 : Fin 2) * Unitary.toUnits (kpartU (m (0 : Fin 2))) = m (0 : Fin 2) := by
    rw [toUnits_kpartU]
    exact bpart_mul_kpart _
  have h1 : leviBpart m (1 : Fin 2) * Unitary.toUnits (kpartU (m (1 : Fin 2))) = m (1 : Fin 2) := by
    rw [toUnits_kpartU]
    exact bpart_mul_kpart _
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hδ).ne',
    Complex.ofReal_one, one_mul]
  exact congrArg₂ (leviMap a p₁ p₂ z₁ z₂ (profileSlice φ k)) h0 h1


/-! ## Linearity and compact finiteness -/

theorem twoBlockSection_add {φ φ' : UN → ℂ} (hφ : IsCompactProfile (blockCat p₁ p₂) φ)
    (hφ' : IsCompactProfile (blockCat p₁ p₂) φ') :
    twoBlockSection a p₁ p₂ z₁ z₂ (φ + φ') =
      twoBlockSection a p₁ p₂ z₁ z₂ φ + twoBlockSection a p₁ p₂ z₁ z₂ φ' := by
  funext g
  have hs : profileSlice (φ + φ') (kpartU g) = profileSlice φ (kpartU g) + profileSlice φ' (kpartU g) :=
    rfl
  simp only [twoBlockSection, Pi.add_apply, hs,
    leviMap_add (isLeviProfile_profileSlice hφ _) (isLeviProfile_profileSlice hφ' _), mul_add]

theorem twoBlockSection_smul (c : ℂ) {φ : UN → ℂ} (hφ : IsCompactProfile (blockCat p₁ p₂) φ) :
    twoBlockSection a p₁ p₂ z₁ z₂ (c • φ) = c • twoBlockSection a p₁ p₂ z₁ z₂ φ := by
  funext g
  have hs : profileSlice (c • φ) (kpartU g) = c • profileSlice φ (kpartU g) := rfl
  simp only [twoBlockSection, Pi.smul_apply, smul_eq_mul, hs,
    leviMap_smul c (isLeviProfile_profileSlice hφ _)]
  ring

/-- The right orthogonal translates of the section span a finite-dimensional space. -/
theorem finiteDimensional_twoBlockSection {φ : UN → ℂ} (hφ : IsCompactProfile (blockCat p₁ p₂) φ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact ℝ (r + t + 2) =>
      fun g : G => twoBlockSection a p₁ p₂ z₁ z₂ φ (g * k.val))) := by
  let S := Submodule.span ℂ (Set.range fun κ : UN => fun x : UN => φ (x * κ))
  have : FiniteDimensional ℂ S := hφ.2.1
  have hS : ∀ ψ ∈ S, IsCompactProfile (blockCat p₁ p₂) ψ := by
    intro ψ hψ
    refine (Submodule.span_le (p := compactProfiles (n := r + t + 1) (blockCat p₁ p₂))).mpr ?_ hψ
    rintro _ ⟨κ, rfl⟩
    exact isCompactProfile_translate hφ κ
  let T : S →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun ψ => twoBlockSection a p₁ p₂ z₁ z₂ ψ
      map_add' := fun ψ ψ' => twoBlockSection_add (hS _ ψ.property) (hS _ ψ'.property)
      map_smul' := fun c ψ => twoBlockSection_smul c (hS _ ψ.property) }
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range T)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  let kU : UN := ⟨((k.val : G) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ), k.property⟩
  have hk : k.val = Unitary.toUnits kU := Units.ext rfl
  refine ⟨⟨fun x => φ (x * kU), Submodule.subset_span ⟨kU, rfl⟩⟩, ?_⟩
  funext g
  change twoBlockSection a p₁ p₂ z₁ z₂ (fun x => φ (x * kU)) g =
    twoBlockSection a p₁ p₂ z₁ z₂ φ (g * k.val)
  rw [hk, twoBlockSection_mul_unitary]

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
