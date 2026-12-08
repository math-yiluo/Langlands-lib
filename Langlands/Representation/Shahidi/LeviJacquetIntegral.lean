import Langlands.Representation.Shahidi.JacquetRadicalProof
import Langlands.HarmonicAnalysis.ActionStableIntegral

/-! # Jacquet integrals stabilized over lattices stable under the Levi unipotent group

The upper unipotent groups `N_r × N_c` act on `r × c` matrices by `(u₁, u₂) • a = u₁ a u₂⁻¹`.
In the coordinates of Shahidi's radicals this is conjugation by the upper unipotent group of
the Levi subgroup normalizing the radical (`upper_leviSmul`, `intertwiningUnipotent_leviSmul`),
and it preserves the two Jacquet kernels. The Jacquet integrals of the published integrands
are stabilized relative to this action (`HasActionStableIntegral`); at ranks `(1, 1)` the
acting group is trivial and the predicates are the published ones.
-/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory

universe u uF uV

section Action

variable {R : Type u} [CommRing R] {r c : ℕ}

/-- `N_r(R) × N_c(R)` acts on `r × c` matrices by `(u₁, u₂) • a = u₁ a u₂⁻¹`. -/
instance leviUnipotentAction :
    DistribMulAction (upperUnipotent r R × upperUnipotent c R) (Matrix (Fin r) (Fin c) R) where
  smul u a := ((u.1 : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) * a *
    (((u.2⁻¹ : upperUnipotent c R) : GeneralLinear c R) : Matrix (Fin c) (Fin c) R)
  one_smul a := by
    show _ * a * _ = a
    simp
  mul_smul u v a := by
    show _ * a * _ = _ * (_ * a * _) * _
    simp [Matrix.mul_assoc]
  smul_zero u := by
    show _ * 0 * _ = 0
    simp
  smul_add u a b := by
    show _ * (a + b) * _ = _ * a * _ + _ * b * _
    simp [Matrix.mul_add, Matrix.add_mul]

theorem leviUnipotent_smul_def (u : upperUnipotent r R × upperUnipotent c R)
    (a : Matrix (Fin r) (Fin c) R) :
    u • a = ((u.1 : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) * a *
      (((u.2⁻¹ : upperUnipotent c R) : GeneralLinear c R) : Matrix (Fin c) (Fin c) R) := rfl

/-- Each element acts by a continuous map. -/
instance [TopologicalSpace R] [IsTopologicalRing R] :
    ContinuousConstSMul (upperUnipotent r R × upperUnipotent c R)
      (Matrix (Fin r) (Fin c) R) :=
  ⟨fun _ => (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const⟩

/-- On the upper radical of block sizes `(r, c)` the action is conjugation by the block
diagonal matrix `diag(u₁, u₂)` of the Levi subgroup `GL_r × GL_c`. -/
theorem upper_leviSmul (u : upperUnipotent r R × upperUnipotent c R)
    (a : Matrix (Fin r) (Fin c) R) :
    upper r c R (u • a) =
      blockSum ((u.1 : GeneralLinear r R), (u.2 : GeneralLinear c R)) * upper r c R a *
        (blockSum ((u.1 : GeneralLinear r R), (u.2 : GeneralLinear c R)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  unfold upper blockSum
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, ← map_mul]
  congr 1
  apply Units.ext
  change Matrix.fromBlocks 1 (u • a) 0 1 *
      Matrix.fromBlocks ((u.1 : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) 0 0
        ((u.2 : GeneralLinear c R) : Matrix (Fin c) (Fin c) R) =
    Matrix.fromBlocks ((u.1 : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) 0 0
        ((u.2 : GeneralLinear c R) : Matrix (Fin c) (Fin c) R) * Matrix.fromBlocks 1 a 0 1
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, leviUnipotent_smul_def]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, Matrix.mul_assoc]
  rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, Units.val_one,
    Matrix.mul_one]

/-- On the exchanged radical `U'` of Shahidi's intertwining integral, whose matrix has
block sizes `(c, r)` inside `GL_(r+c)`, the action of `N_c × N_r` is conjugation by the
transported block diagonal matrix `diag(u₁, u₂)` of the Levi subgroup `GL_c × GL_r`. -/
theorem intertwiningUnipotent_leviSmul (u : upperUnipotent c R × upperUnipotent r R)
    (a : Matrix (Fin c) (Fin r) R) :
    intertwiningUnipotent r c R (u • a) =
      swapRank r c R (blockSum ((u.1 : GeneralLinear c R), (u.2 : GeneralLinear r R))) *
        intertwiningUnipotent r c R a *
        (swapRank r c R (blockSum ((u.1 : GeneralLinear c R), (u.2 : GeneralLinear r R))))⁻¹ := by
  rw [intertwiningUnipotent, intertwiningUnipotent, upper_leviSmul, map_mul, map_mul, map_inv]

/-- The corner entry `a_(last, 0)` is invariant. -/
theorem leviUnipotent_smul_last_zero {r c : ℕ}
    (u : upperUnipotent (r + 1) R × upperUnipotent (c + 1) R)
    (a : Matrix (Fin (r + 1)) (Fin (c + 1)) R) :
    (u • a) (Fin.last r) 0 = a (Fin.last r) 0 := by
  have hd₁ : ((u.1 : GeneralLinear (r + 1) R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
      (Fin.last r) (Fin.last r) = 1 :=
    UpperUnipotent.entry_diag u.1 (Fin.last r)
  have hd₂ : (((u.2⁻¹ : upperUnipotent (c + 1) R) : GeneralLinear (c + 1) R) :
      Matrix (Fin (c + 1)) (Fin (c + 1)) R) 0 0 = 1 :=
    UpperUnipotent.entry_diag u.2⁻¹ 0
  have hz₁ : ∀ k, k ≠ Fin.last r →
      ((u.1 : GeneralLinear (r + 1) R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
        (Fin.last r) k = 0 :=
    fun k hk => UpperUnipotent.entry_eq_zero u.1 (lt_of_le_of_ne (Fin.le_last k) hk)
  have hz₂ : ∀ l, l ≠ 0 → (((u.2⁻¹ : upperUnipotent (c + 1) R) : GeneralLinear (c + 1) R) :
      Matrix (Fin (c + 1)) (Fin (c + 1)) R) l 0 = 0 :=
    fun l hl => UpperUnipotent.entry_eq_zero u.2⁻¹ (Fin.pos_iff_ne_zero.mpr hl)
  rw [leviUnipotent_smul_def, Matrix.mul_apply,
    Fintype.sum_eq_single 0 (fun l hl => by rw [hz₂ l hl, mul_zero]), Matrix.mul_apply,
    Fintype.sum_eq_single (Fin.last r) (fun k hk => by rw [hz₁ k hk, zero_mul]), hd₁, hd₂,
    one_mul, mul_one]

/-- The upper unipotent group of rank one is trivial. -/
instance subsingleton_upperUnipotent_one : Subsingleton (upperUnipotent 1 R) := by
  refine ⟨fun g h => Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact (UpperUnipotent.entry_diag g 0).trans (UpperUnipotent.entry_diag h 0).symm

end Action

section Kernels

variable {F : Type uF} [Field F] [TopologicalSpace F]
variable (m n : ℕ) (ψ : UnitaryAdditiveCharacter F)

/-- The conjugate character on the original radical is `ψ(-a_(m, 0))`. -/
theorem upperJacquetKernel_eq_neg_corner (a : Matrix (Fin (m + 1)) (Fin (n + 1)) F) :
    upperJacquetKernel m n ψ a = ψ.complex (-(a (Fin.last m) 0)) := by
  rw [upperJacquetKernel_eq_inv, upperCharacter_apply,
    RankinSelberg.TwoBlockJacquet.sum_superdiagonal_upper, AddChar.map_neg_eq_inv]

/-- The kernel of the Jacquet integral is invariant under `N_(n+1) × N_(m+1)`. -/
theorem intertwiningJacquetKernel_leviSmul
    (u : upperUnipotent (n + 1) F × upperUnipotent (m + 1) F)
    (a : Matrix (Fin (n + 1)) (Fin (m + 1)) F) :
    intertwiningJacquetKernel m n ψ (u • a) = intertwiningJacquetKernel m n ψ a := by
  rw [intertwiningJacquetKernel_eq_neg_corner, intertwiningJacquetKernel_eq_neg_corner,
    leviUnipotent_smul_last_zero]

/-- The kernel of the swapped Jacquet integral is invariant under `N_(m+1) × N_(n+1)`. -/
theorem upperJacquetKernel_leviSmul
    (u : upperUnipotent (m + 1) F × upperUnipotent (n + 1) F)
    (a : Matrix (Fin (m + 1)) (Fin (n + 1)) F) :
    upperJacquetKernel m n ψ (u • a) = upperJacquetKernel m n ψ a := by
  rw [upperJacquetKernel_eq_neg_corner, upperJacquetKernel_eq_neg_corner,
    leviUnipotent_smul_last_zero]

end Kernels

section Integrals

variable {F : Type uF} [Field F] [TopologicalSpace F]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (m n : ℕ) (ψ : UnitaryAdditiveCharacter F) (ℓ : V →ₗ[ℂ] ℂ)
variable [IsTopologicalRing F] [MeasurableSpace F]

/-- The Jacquet integral (0.2) of `f` stabilizes to `z` relative to the Levi unipotent
group `N_(n+1)(F) × N_(m+1)(F)` acting on the exchanged radical coordinates. -/
def HasLeviJacquetIntegral
    (μ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F))
    (f : GeneralLinear (m + 1 + (n + 1)) F → V) (z : ℂ) : Prop :=
  HasActionStableIntegral (upperUnipotent (n + 1) F × upperUnipotent (m + 1) F) μ
    (jacquetIntegrand m n ψ ℓ f) z

/-- The swapped Jacquet integral of `f` stabilizes to `z` relative to the Levi unipotent
group `N_(m+1)(F) × N_(n+1)(F)` acting on the original radical coordinates. -/
def HasLeviSwappedJacquetIntegral
    (μ : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F))
    (f : GeneralLinear (m + 1 + (n + 1)) F → V) (z : ℂ) : Prop :=
  HasActionStableIntegral (upperUnipotent (m + 1) F × upperUnipotent (n + 1) F) μ
    (swappedJacquetIntegrand m n ψ ℓ f) z

omit [IsTopologicalRing F] in
/-- At ranks `(1, 1)` the Levi unipotent group is trivial: the Levi-stabilized Jacquet
integral is the published `HasJacquetIntegral 0 0`. -/
theorem hasLeviJacquetIntegral_zero_zero_iff
    (μ : Measure (Matrix (Fin (0 + 1)) (Fin (0 + 1)) F))
    (f : GeneralLinear (0 + 1 + (0 + 1)) F → V) (z : ℂ) :
    HasLeviJacquetIntegral 0 0 ψ ℓ μ f z ↔ HasJacquetIntegral 0 0 ψ ℓ μ f z :=
  haveI : Subsingleton (upperUnipotent (0 + 1) F) := subsingleton_upperUnipotent_one
  hasActionStableIntegral_iff_of_subsingleton

omit [IsTopologicalRing F] in
/-- At ranks `(1, 1)` the Levi-stabilized swapped Jacquet integral is the published
`HasSwappedJacquetIntegral 0 0`. -/
theorem hasLeviSwappedJacquetIntegral_zero_zero_iff
    (μ : Measure (Matrix (Fin (0 + 1)) (Fin (0 + 1)) F))
    (f : GeneralLinear (0 + 1 + (0 + 1)) F → V) (z : ℂ) :
    HasLeviSwappedJacquetIntegral 0 0 ψ ℓ μ f z ↔ HasSwappedJacquetIntegral 0 0 ψ ℓ μ f z :=
  haveI : Subsingleton (upperUnipotent (0 + 1) F) := subsingleton_upperUnipotent_one
  hasActionStableIntegral_iff_of_subsingleton

end Integrals

end Langlands.Shahidi
