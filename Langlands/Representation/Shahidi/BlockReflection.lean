import Langlands.Representation.Shahidi.SwappedJacquetTransport
import Langlands.Representation.Shahidi.QuotientTransport
import Langlands.Representation.Shahidi.LeviJacquetIntegral
import Langlands.Representation.Induction.RankCast

/-! # Inverse transpose and reversal of two blocks -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear

universe u

variable (m n : ℕ) (R : Type u) [CommRing R]

/-- The negative transpose with row and column orders reversed. -/
def radicalReflection : Matrix (Fin m) (Fin n) R ≃+ Matrix (Fin n) (Fin m) R where
  toFun X := Matrix.of fun i j => -X j.rev i.rev
  invFun Y := Matrix.of fun i j => -Y j.rev i.rev
  left_inv X := by ext i j; simp
  right_inv Y := by ext i j; simp
  map_add' X Y := by ext i j; simp [add_comm]

@[simp] theorem radicalReflection_apply (X : Matrix (Fin m) (Fin n) R) (i : Fin n) (j : Fin m) :
    radicalReflection m n R X i j = -X j.rev i.rev := rfl

/-- Long Weyl conjugation of the inverse transpose, with the reversed total rank. -/
def blockReflection : GeneralLinear (m + n) R ≃* GeneralLinear (n + m) R :=
  (quotientReflection (m + n) R).trans (swapRank n m R)

theorem blockReflection_entry (g : GeneralLinear (m + n) R) (i j : Fin (n + m)) :
    blockReflection m n R g i j = g⁻¹ (Fin.cast (Nat.add_comm n m) j).rev
      (Fin.cast (Nat.add_comm n m) i).rev := by
  change quotientReflection (m + n) R g (Fin.cast (Nat.add_comm n m) i)
    (Fin.cast (Nat.add_comm n m) j) = _
  rw [quotientReflection_apply, weylLong_conjugate_entry, inverseTranspose_entry]

private theorem rev_first (i : Fin n) :
    (Fin.cast (Nat.add_comm n m) (i.castAdd m)).rev = i.rev.natAdd m := by
  ext
  simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  omega

private theorem rev_second (i : Fin m) :
    (Fin.cast (Nat.add_comm n m) (i.natAdd n)).rev = i.rev.castAdd n := by
  ext
  simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  omega

theorem blockReflection_swapRank (g : GeneralLinear (n + m) R) :
    blockReflection m n R (swapRank m n R g) = swapRank n m R (blockReflection n m R g) := by
  ext i j
  rw [blockReflection_entry, ← map_inv]
  change g⁻¹ (Fin.cast (Nat.add_comm m n) _) (Fin.cast (Nat.add_comm m n) _) =
    blockReflection n m R g (Fin.cast (Nat.add_comm n m) i) (Fin.cast (Nat.add_comm n m) j)
  rw [blockReflection_entry]
  apply congrArg₂ (fun i j => g⁻¹ i j) <;> ext <;> simp only [Fin.val_rev, Fin.val_cast] <;> omega

@[simp] theorem blockReflection_involutive (g : GeneralLinear (m + n) R) :
    blockReflection n m R (blockReflection m n R g) = g := by
  ext i j
  rw [blockReflection_entry, ← map_inv, blockReflection_entry, inv_inv]
  apply congrArg₂ (fun i j => g i j) <;> ext <;> simp only [Fin.val_rev, Fin.val_cast] <;> omega

theorem blockReflection_blockSum (g : GeneralLinear m R) (h : GeneralLinear n R) :
    blockReflection m n R (blockSum (g, h)) = blockSum (quotientReflection n R h, quotientReflection m R g) := by
  ext i j
  rw [blockReflection_entry, ← map_inv, show (g, h)⁻¹ = (g⁻¹, h⁻¹) from rfl]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [rev_first, rev_second, blockSum_apply_left, blockSum_apply_right,
      blockSum_apply_left_right, blockSum_apply_right_left, quotientReflection_apply,
      weylLong_conjugate_entry, inverseTranspose_entry]

theorem blockReflection_upper (X : Matrix (Fin m) (Fin n) R) :
    blockReflection m n R (upper m n R X) = upper n m R (radicalReflection m n R X) := by
  ext i j
  rw [blockReflection_entry, ← upper_neg]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [rev_first, rev_second, upper_first_first, upper_first_second, upper_second_first,
      upper_second_second, radicalReflection_apply, Matrix.neg_apply, Fin.rev_inj, eq_comm]

theorem blockReflection_intertwiningUnipotent (X : Matrix (Fin n) (Fin m) R) :
    blockReflection m n R (intertwiningUnipotent m n R X) =
      intertwiningUnipotent n m R (radicalReflection n m R X) := by
  rw [intertwiningUnipotent, blockReflection_swapRank, blockReflection_upper]
  rfl

theorem blockReflection_blockWeyl :
    blockReflection m n R (blockWeyl m n R) = blockWeyl n m R := by
  ext i j
  rw [blockReflection_entry, ← swapRank_blockWeyl]
  change blockWeyl n m R (Fin.cast (Nat.add_comm m n) _) (Fin.cast (Nat.add_comm m n) _) = _
  obtain ⟨k, rfl⟩ := (finCongr (Nat.add_comm m n)).surjective j
  change blockWeyl n m R (Fin.cast (Nat.add_comm m n) (Fin.cast (Nat.add_comm n m)
    (Fin.cast (Nat.add_comm m n) k)).rev) _ = blockWeyl n m R i (Fin.cast (Nat.add_comm m n) k)
  have hcast : Fin.cast (Nat.add_comm m n) (Fin.cast (Nat.add_comm n m) (Fin.cast (Nat.add_comm m n) k)).rev = (Fin.cast (Nat.add_comm m n) k).rev := by
    ext; simp only [Fin.val_cast, Fin.val_rev]; omega
  rw [hcast]
  induction i using Fin.addCases <;> induction k using Fin.addCases <;>
    simp only [rev_first, rev_second, blockWeyl_top_left, blockWeyl_top_right,
      blockWeyl_bottom_left, blockWeyl_bottom_right, Fin.rev_inj, eq_comm]

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_blockReflection : Continuous (blockReflection m n R) :=
  (continuous_reindex_finCongr _).comp (quotientReflectionContinuous (m + n) R).continuous

theorem continuous_radicalReflection : Continuous (radicalReflection m n R) := by
  refine continuous_matrix fun i j => ?_
  simp only [radicalReflection_apply]
  fun_prop

/-- Reflect and interchange the two unipotent groups acting on the radical. -/
def leviUnipotentReflection :
    (upperUnipotent m R × upperUnipotent n R) ≃ₜ* (upperUnipotent n R × upperUnipotent m R) where
  toFun u := (⟨quotientReflection n R u.2, quotientReflection_mem n R _ u.2.property⟩,
    ⟨quotientReflection m R u.1, quotientReflection_mem m R _ u.1.property⟩)
  invFun u := (⟨quotientReflection m R u.2, quotientReflection_mem m R _ u.2.property⟩,
    ⟨quotientReflection n R u.1, quotientReflection_mem n R _ u.1.property⟩)
  left_inv u := Prod.ext (Subtype.ext (quotientReflection_involutive m R u.1))
    (Subtype.ext (quotientReflection_involutive n R u.2))
  right_inv u := Prod.ext (Subtype.ext (quotientReflection_involutive n R u.1))
    (Subtype.ext (quotientReflection_involutive m R u.2))
  map_mul' u v := Prod.ext (Subtype.ext (map_mul (quotientReflection n R) u.2.val v.2.val))
    (Subtype.ext (map_mul (quotientReflection m R) u.1.val v.1.val))
  continuous_toFun := by
    exact (((quotientReflectionContinuous n R).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _).prodMk
      (((quotientReflectionContinuous m R).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
  continuous_invFun := by
    exact (((quotientReflectionContinuous m R).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _).prodMk
      (((quotientReflectionContinuous n R).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _)

theorem radicalReflection_leviSmul (u : upperUnipotent m R × upperUnipotent n R)
    (X : Matrix (Fin m) (Fin n) R) :
    radicalReflection m n R (u • X) = leviUnipotentReflection m n R u • radicalReflection m n R X := by
  apply upper_injective n m R
  rw [← blockReflection_upper, upper_leviSmul, map_mul, map_mul, map_inv, blockReflection_blockSum,
    blockReflection_upper, upper_leviSmul]
  rfl

end Langlands.Shahidi
