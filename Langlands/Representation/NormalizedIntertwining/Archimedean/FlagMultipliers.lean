import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionBruhatUniqueness
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviIwasawa
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviDerivative
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviConjugationMeasure
import Langlands.Representation.Archimedean.TranslateFinite

/-!
# Flag Gram multipliers of block inductions

For a block shape `B` of `N`, the flag Gram matrices `kᴴ E_i k` of a unitary `k` (with `E_i`
the diagonal idempotent of block `i`) are invariant under left multiplication by block diagonal
unitaries and determine `k` up to such a factor. Composed with a smooth compact Iwasawa factor
`κ`, polynomials in their real coordinates are smooth, left invariant under the standard block
parabolic and `K`-finite functions on `GL_N(F)`, and multiplying a `K`-finite vector of `I(π, s)`
by them stays in `I(π, s)`. The file also proves the block form of Bruhat uniqueness for the
cells `w_σ⁻¹ n(x)`. See the paired Markdown.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.GeneralLinear.BlockShape Langlands.Geometric
  Langlands.Archimedean
open Langlands.Archimedean.TranslateFinite (IsTranslateFinite isTranslateFinite_const
  isTranslateFinite_add isTranslateFinite_mul)

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ}

/-! ### Block Bruhat uniqueness -/

section Bruhat

private theorem index_lt_index_iff (C : BlockShape N) (k : Fin C.length) (y y' : Fin (C.size k)) :
    C.index k y < C.index k y' ↔ y < y' := by
  change C.indexEquiv ⟨k, y⟩ < C.indexEquiv ⟨k, y'⟩ ↔ _
  rw [Fin.lt_def, Fin.lt_def]
  simp only [BlockShape.indexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply]
  omega

variable (B : BlockShape N)

private theorem exists_index_permute (e : Equiv.Perm (Fin B.length)) (p : Fin N) :
    ∃ (k : Fin B.length) (y : Fin (B.size (e k))), p = B.index (e k) y := by
  obtain ⟨⟨k, y⟩, hk⟩ := (B.permuteIndexEquiv e).surjective (B.indexEquiv.symm p)
  refine ⟨k, y, ?_⟩
  rw [← B.indexEquiv.apply_symm_apply p, ← hk]
  rfl

variable (σ : Equiv.Perm (Fin B.length))

/-- An element `m` of `U ∩ τ U⁻ τ⁻¹`, `τ = B.blockPermutation σ⁻¹`, whose conjugate by the
inverse Tits lift of `τ` lies in the standard block parabolic of `B` is the identity. -/
theorem eq_one_of_mem_inversionUnipotent_of_mem_parabolic {m : Langlands.GeneralLinear N F}
    (hm : m ∈ inversionUnipotent F (B.blockPermutation σ⁻¹))
    (hP : (titsLift F (B.blockPermutation σ⁻¹))⁻¹ * m * titsLift F (B.blockPermutation σ⁻¹) ∈
      B.parabolic F) : m = 1 := by
  set τ := B.blockPermutation σ⁻¹ with hτ
  set P := permutation N F τ with hPdef
  set S := titsSign F τ with hS
  have hL : P⁻¹ * m * P ∈ lowerUnipotent N F := by
    have h := hm.2
    change permutation N F τ⁻¹ * m * (permutation N F τ⁻¹)⁻¹ ∈ lowerUnipotent N F at h
    rwa [map_inv, inv_inv] at h
  have hSP : S ∈ B.parabolic F :=
    B.mem_parabolic_of_isUpperTriangular _ (Matrix.blockTriangular_diagonal _)
  have hconj : P⁻¹ * m * P = S * ((titsLift F τ)⁻¹ * m * titsLift F τ) * S⁻¹ := by
    simp only [titsLift, ← hPdef, ← hS, _root_.mul_inv_rev]
    group
  have hLP : P⁻¹ * m * P ∈ B.parabolic F := by
    rw [hconj]
    exact mul_mem (mul_mem hSP hP) (inv_mem hSP)
  have hentry : ∀ p q, (P⁻¹ * m * P : Langlands.GeneralLinear N F) p q = m (τ p) (τ q) := by
    intro p q
    have h := permutation_conjugate_entry N F τ⁻¹ m p q
    simp only [map_inv, inv_inv] at h
    exact h
  have hmU : m ∈ upperUnipotent N F := hm.1
  rw [mem_upperUnipotent_iff] at hmU
  have hL1 : P⁻¹ * m * P = 1 := by
    rw [mem_lowerUnipotent_iff] at hL
    refine Matrix.GeneralLinearGroup.ext fun p q => ?_
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · rw [hL.1 p q hpq, Units.val_one, Matrix.one_apply_ne hpq.ne]
    · rw [hL.2 p, Units.val_one, Matrix.one_apply_eq]
    · rw [Units.val_one, Matrix.one_apply_ne hpq.ne']
      obtain ⟨k, y, rfl⟩ := exists_index_permute B σ⁻¹ p
      obtain ⟨k', y', rfl⟩ := exists_index_permute B σ⁻¹ q
      rcases lt_trichotomy (σ⁻¹ k) (σ⁻¹ k') with hkk | hkk | hkk
      · exact absurd hpq (lt_asymm (B.index_lt_index_of_block_lt hkk y y'))
      · have hk : k = k' := σ⁻¹.injective hkk
        subst hk
        rw [hentry, hτ, blockPermutation_index, blockPermutation_index]
        refine hmU.1 _ _ ?_
        exact (index_lt_index_iff (B.permute σ⁻¹) k y' y).mpr
          ((index_lt_index_iff B (σ⁻¹ k) y' y).mp hpq)
      · exact (B.mem_parabolic_iff F _).mp hLP (σ⁻¹ k) (σ⁻¹ k') y y' hkk
  calc m = P * (P⁻¹ * m * P) * P⁻¹ := by group
    _ = 1 := by rw [hL1, mul_one, mul_inv_cancel]

/-- **Block Bruhat uniqueness.** If `(w_σ⁻¹ n(x)) (w_σ⁻¹ n(x'))⁻¹` lies in the standard block
parabolic of `B`, then `x = x'`. -/
theorem eq_of_mem_parabolic_weyl_inversionRadical {x x' : InversionCoordinates B σ → F}
    (h : ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x) *
      ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x')⁻¹ ∈ B.parabolic F) :
    x = x' := by
  set m := inversionRadical F B σ x * (inversionRadical F B σ x')⁻¹ with hm
  have hmem : m ∈ inversionUnipotent F (B.blockPermutation σ⁻¹) :=
    Subgroup.mul_mem _ (inversionRadical_mem_inversionUnipotent B σ x)
      (Subgroup.inv_mem _ (inversionRadical_mem_inversionUnipotent B σ x'))
  have hconj : ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x) *
      ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x')⁻¹ =
      (titsLift F (B.blockPermutation σ⁻¹))⁻¹ * m * titsLift F (B.blockPermutation σ⁻¹) := by
    simp only [weylRepresentative, hm, _root_.mul_inv_rev]
    group
  rw [hconj] at h
  have h1 := eq_one_of_mem_inversionUnipotent_of_mem_parabolic B σ hmem h
  rw [hm, mul_inv_eq_one] at h1
  exact inversionRadical_injective B σ h1

end Bruhat

/-! ### Flag Gram matrices -/

section FlagGram

variable (B : BlockShape N)

/-- The diagonal idempotent `E_i` of the coordinates of block `i`. -/
def blockIdempotent (i : Fin B.length) : Matrix (Fin N) (Fin N) F :=
  Matrix.diagonal fun a => if blockIndex B a = i then 1 else 0

/-- The flag Gram matrix `Xᴴ E_i X`; for unitary `X` it is the orthogonal projection onto the
span of the rows of `X` in block `i`. -/
def flagGram (X : Matrix (Fin N) (Fin N) F) (i : Fin B.length) : Matrix (Fin N) (Fin N) F :=
  Xᴴ * blockIdempotent B i * X

theorem flagGram_apply (X : Matrix (Fin N) (Fin N) F) (i : Fin B.length) (j l : Fin N) :
    flagGram B X i j l =
      ∑ a, star (X a j) * (if blockIndex B a = i then 1 else 0) * X a l := by
  rw [flagGram, blockIdempotent, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

variable {B}

theorem IsBlockDiagonal.mul_blockIdempotent {M : Matrix (Fin N) (Fin N) F}
    (hM : IsBlockDiagonal B M) (i : Fin B.length) :
    M * blockIdempotent B i = blockIdempotent B i * M := by
  ext a b
  simp only [blockIdempotent, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases ha : blockIndex B a = i <;> by_cases hb : blockIndex B b = i
  · simp [ha, hb]
  · simp [ha, hb, hM a b fun h => hb (h.symm.trans ha)]
  · simp [ha, hb, hM a b fun h => ha (h.trans hb)]
  · simp [ha, hb]

theorem isBlockDiagonal_of_commute {M : Matrix (Fin N) (Fin N) F}
    (h : ∀ i, M * blockIdempotent B i = blockIdempotent B i * M) : IsBlockDiagonal B M := by
  intro a b hab
  have h' := congrFun (congrFun (h (blockIndex B a)) a) b
  simp only [blockIdempotent, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Ne.symm hab, ite_false, mul_zero] at h'
  simpa using h'.symm

theorem flagGram_mul_left {u : Matrix (Fin N) (Fin N) F} (hu : IsBlockDiagonal B u)
    (hu' : uᴴ * u = 1) (X : Matrix (Fin N) (Fin N) F) (i : Fin B.length) :
    flagGram B (u * X) i = flagGram B X i := by
  simp only [flagGram, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blockIdempotent B i) u X, ← hu.mul_blockIdempotent i,
    Matrix.mul_assoc u, ← Matrix.mul_assoc uᴴ u, hu', Matrix.one_mul]

theorem flagGram_mul_right (X Y : Matrix (Fin N) (Fin N) F) (i : Fin B.length) :
    flagGram B (X * Y) i = Yᴴ * flagGram B X i * Y := by
  simp only [flagGram, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem flagGram_mul_right_apply (X Y : Matrix (Fin N) (Fin N) F) (i : Fin B.length)
    (j l : Fin N) :
    flagGram B (X * Y) i j l = ∑ a, ∑ b, (star (Y a j) * Y b l) * flagGram B X i a b := by
  rw [flagGram_mul_right, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Unitary matrices with the same flag Gram matrices differ by a block diagonal factor. -/
theorem isBlockDiagonal_of_flagGram_eq {X X' : Matrix (Fin N) (Fin N) F} (hX : X * Xᴴ = 1)
    (hX' : X' * X'ᴴ = 1) (h : ∀ i, flagGram B X i = flagGram B X' i) :
    IsBlockDiagonal B (X' * Xᴴ) := by
  refine isBlockDiagonal_of_commute fun i => ?_
  have h1 : X' * flagGram B X i = blockIdempotent B i * X' := by
    rw [h i, flagGram, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hX', Matrix.one_mul]
  calc X' * Xᴴ * blockIdempotent B i = X' * Xᴴ * blockIdempotent B i * (X * Xᴴ) := by
        rw [hX, Matrix.mul_one]
    _ = X' * flagGram B X i * Xᴴ := by simp only [flagGram, Matrix.mul_assoc]
    _ = blockIdempotent B i * (X' * Xᴴ) := by rw [h1, Matrix.mul_assoc]

theorem mem_parabolic_of_isBlockDiagonal {u : Langlands.GeneralLinear N F}
    (hu : IsBlockDiagonal B (u : Matrix (Fin N) (Fin N) F)) : u ∈ B.parabolic F := by
  rw [B.mem_parabolic_iff F]
  intro i j a b hji
  apply hu
  rw [blockIndex_index, blockIndex_index]
  exact hji.ne'

variable (B)

/-- The indices of the real coordinates of the flag Gram matrices. -/
abbrev FlagIndex := (Fin B.length × Fin N × Fin N) × Bool

/-- The real (`false`) and imaginary (`true`) parts of the entries of the flag Gram
matrices. -/
def flagCoordinate (α : FlagIndex B) (X : Matrix (Fin N) (Fin N) F) : ℝ :=
  bif α.2 then RCLike.im (flagGram B X α.1.1 α.1.2.1 α.1.2.2)
    else RCLike.re (flagGram B X α.1.1 α.1.2.1 α.1.2.2)

theorem continuous_flagCoordinate (α : FlagIndex B) :
    Continuous (flagCoordinate (F := F) B α) := by
  obtain ⟨⟨i, j, l⟩, c⟩ := α
  have hent : Continuous fun X : Matrix (Fin N) (Fin N) F => flagGram B X i j l := by
    simp only [flagGram_apply]
    exact continuous_finsetSum _ fun a _ =>
      ((continuous_star.comp (continuous_id.matrix_elem a j)).mul continuous_const).mul
        (continuous_id.matrix_elem a l)
  cases c
  · exact RCLike.continuous_re.comp hent
  · exact RCLike.continuous_im.comp hent

theorem flagGram_eq_of_flagCoordinate_eq {X X' : Matrix (Fin N) (Fin N) F}
    (h : ∀ α, flagCoordinate B α X = flagCoordinate B α X') (i : Fin B.length) :
    flagGram B X i = flagGram B X' i := by
  ext j l
  exact RCLike.ext (h ((i, j, l), false)) (h ((i, j, l), true))

/-- Right multiplication by `Y` acts linearly on the flag coordinates. -/
theorem flagCoordinate_mul_right_mem {T : Type*} (M : T → Matrix (Fin N) (Fin N) F)
    (Y : Matrix (Fin N) (Fin N) F) (α : FlagIndex B) :
    (fun t => (flagCoordinate B α (M t * Y) : ℂ)) ∈
      Submodule.span ℂ (Set.range fun β : FlagIndex B => fun t => (flagCoordinate B β (M t) : ℂ)) := by
  obtain ⟨⟨i, j, l⟩, c⟩ := α
  set W := Submodule.span ℂ
    (Set.range fun β : FlagIndex B => fun t => (flagCoordinate B β (M t) : ℂ))
  have hmem : ∀ β, (fun t => (flagCoordinate B β (M t) : ℂ)) ∈ W :=
    fun β => Submodule.subset_span ⟨β, rfl⟩
  cases c
  · have heq : (fun t => (flagCoordinate B ((i, j, l), false) (M t * Y) : ℂ)) =
        ∑ a, ∑ b, ((((RCLike.re (star (Y a j) * Y b l) : ℝ) : ℂ) •
            fun t => (flagCoordinate B ((i, a, b), false) (M t) : ℂ)) -
          (((RCLike.im (star (Y a j) * Y b l) : ℝ) : ℂ) •
            fun t => (flagCoordinate B ((i, a, b), true) (M t) : ℂ))) := by
      funext t
      simp only [flagCoordinate, Bool.cond_false, Bool.cond_true, flagGram_mul_right_apply, map_sum,
        RCLike.mul_re, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rfl
    rw [heq]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _))
  · have heq : (fun t => (flagCoordinate B ((i, j, l), true) (M t * Y) : ℂ)) =
        ∑ a, ∑ b, ((((RCLike.re (star (Y a j) * Y b l) : ℝ) : ℂ) •
            fun t => (flagCoordinate B ((i, a, b), true) (M t) : ℂ)) +
          (((RCLike.im (star (Y a j) * Y b l) : ℝ) : ℂ) •
            fun t => (flagCoordinate B ((i, a, b), false) (M t) : ℂ))) := by
      funext t
      simp only [flagCoordinate, Bool.cond_false, Bool.cond_true, flagGram_mul_right_apply, map_sum,
        RCLike.mul_im, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rfl
    rw [heq]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _))

end FlagGram

/-! ### Multipliers of `I(π, s)` invariant under the standard block parabolic -/

section Multipliers

variable (B : BlockShape N)

private theorem contMDiff_mul_functions {w f : Langlands.GeneralLinear N F → ℂ}
    (hw : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ w)
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (w * f) :=
  LeviTensor.contMDiff_mul_fun hw hf

private theorem slice_invariant_mul {s : Fin B.length → ℂ} {w : Langlands.GeneralLinear N F → ℂ}
    (hwP : ∀ p ∈ B.parabolic F, ∀ g, w (p * g) = w g) (f : Langlands.GeneralLinear N F → ℂ)
    (g : Langlands.GeneralLinear N F) :
    slice B s (w * f) g = w g • slice B s f g := by
  funext m
  have hw' := hwP _ (B.leviInParabolic F m).2 g
  simp only [B.leviInParabolic_val] at hw'
  simp only [slice, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hw']
  ring

private theorem invariant_mul_mem_covariantFunctions {π : Blocks F B} {s : Fin B.length → ℂ}
    {w f : Langlands.GeneralLinear N F → ℂ} (hwP : ∀ p ∈ B.parabolic F, ∀ g, w (p * g) = w g)
    (hf : f ∈ covariantFunctions π s) : w * f ∈ covariantFunctions π s := by
  refine ⟨fun u hu g => ?_, fun g => ?_⟩
  · have hf' := hf.1 u hu g
    obtain ⟨p, -, rfl⟩ := hu
    change w (p.val * g) * f (p.val * g) = w g * f g
    change f (p.val * g) = f g at hf'
    rw [hwP _ p.2 g, hf']
  · rw [slice_invariant_mul B hwP]
    exact (leviProduct π).smul_mem _ (hf.2 g)

private theorem iteratedRightDerivative_invariant_mul_mem {π : Blocks F B}
    {s : Fin B.length → ℂ} (Xs : List (Matrix (Fin N) (Fin N) F))
    {w f : Langlands.GeneralLinear N F → ℂ} (hws : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ w)
    (hwP : ∀ p ∈ B.parabolic F, ∀ g, w (p * g) = w g) (hf : f ∈ inducedSpace π s) :
    iteratedRightDerivative F Xs (w * f) ∈ covariantFunctions π s := by
  induction Xs using List.reverseRecOn generalizing w f with
  | nil => exact invariant_mul_mem_covariantFunctions B hwP (hf.2 [])
  | append_singleton Xs X ih =>
    rw [iteratedRightDerivative_append]
    change iteratedRightDerivative F Xs (rightDerivative (matrixModel F N) X (w * f)) ∈
      covariantFunctions π s
    have hprod : rightDerivative (matrixModel F N) X (w * f) =
        rightDerivative (matrixModel F N) X w * f + w * rightDerivative (matrixModel F N) X f :=
      funext fun g => LeviTensor.rightDerivative_mul hws hf.1 X g
    rw [hprod]
    have hwd := contMDiff_rightDerivative hws X
    have hfd := rightDerivative_mem_inducedSpace hf X
    rw [iteratedRightDerivative_add (contMDiff_mul_functions hwd hf.1)
      (contMDiff_mul_functions hws hfd.1)]
    refine (covariantFunctions π s).add_mem (ih hwd (fun p hp g => ?_) hf) (ih hws hwP hfd)
    have h := rightDerivative_mul_left_of_eq hws (c := 1)
      (fun g => by rw [hwP p hp g, one_mul]) X g
    rwa [one_mul] at h

/-- **Multipliers.** A smooth `K`-finite function on `GL_N(F)` invariant under left
translation by the standard block parabolic multiplies the `K`-finite vectors of `I(π, s)`
into themselves. -/
theorem mul_mem_inducedKFinite {π : Blocks F B} {s : Fin B.length → ℂ}
    {w : Langlands.GeneralLinear N F → ℂ} (hws : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ w)
    (hwP : ∀ p ∈ B.parabolic F, ∀ g, w (p * g) = w g)
    (hwK : IsTranslateFinite (fun k : unitaryCompact F N => (k : Langlands.GeneralLinear N F)) w)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedKFinite π s) :
    w * f ∈ inducedKFinite π s :=
  ⟨⟨contMDiff_mul_functions hws hf.1.1,
    fun Xs => iteratedRightDerivative_invariant_mul_mem B Xs hws hwP hf.1⟩,
    isTranslateFinite_mul hwK hf.2⟩

end Multipliers

/-! ### Flag polynomials of a compact Iwasawa factor -/

namespace LeviTensor.CompactFactor

variable (κ : CompactFactor F N) (B : BlockShape N)

/-- If `κ(x) = m k` with `m` in the block Levi and `k` unitary, then `κ(x)` and `k` have the
same flag Gram matrices. -/
theorem flagGram_toFun_of_part_eq {x k : Langlands.GeneralLinear N F} {q : B.Levi F}
    (hk : k ∈ unitaryCompact F N) (h : κ.part x = B.leviEmbedding F q * k) (i : Fin B.length) :
    flagGram B (κ.toFun x) i = flagGram B (k : Matrix (Fin N) (Fin N) F) i := by
  have hu : B.leviEmbedding F q ∈ unitaryCompact F N := by
    have hq : B.leviEmbedding F q = κ.part x * k⁻¹ := by rw [h]; group
    rw [hq]
    exact mul_mem (κ.part_mem x) (inv_mem hk)
  have hu' : ((B.leviEmbedding F q : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F)ᴴ * (B.leviEmbedding F q : Langlands.GeneralLinear N F) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hu
  rw [← κ.part_val, h, Units.val_mul]
  exact flagGram_mul_left (isBlockDiagonal_leviEmbedding B q) hu' _ i

/-- The flag Gram matrices of `κ(p g)` and `κ(g)` agree for `p` in the standard parabolic. -/
theorem flagGram_toFun_mul_left {p : Langlands.GeneralLinear N F} (hp : p ∈ B.parabolic F)
    (g : Langlands.GeneralLinear N F) (i : Fin B.length) :
    flagGram B (κ.toFun (p * g : Langlands.GeneralLinear N F)) i = flagGram B (κ.toFun g) i := by
  obtain ⟨q, -, hq, -⟩ := κ.exists_leviCompact_of_eq_mul B (x := p * g)
    (⟨p, hp⟩ * κ.parabolicPart B g) (κ.part_mem g)
    (by rw [Subgroup.coe_mul, Subgroup.coe_mk, mul_assoc, κ.parabolicPart_mul_part])
  exact κ.flagGram_toFun_of_part_eq B (κ.part_mem g) hq i

/-- The flag Gram matrices of `κ(g k)` are those of `κ(g) k` for `k ∈ K`. -/
theorem flagGram_toFun_mul_unitary {k : Langlands.GeneralLinear N F}
    (hk : k ∈ unitaryCompact F N) (g : Langlands.GeneralLinear N F) (i : Fin B.length) :
    flagGram B (κ.toFun (g * k : Langlands.GeneralLinear N F)) i =
      flagGram B (κ.toFun g * (k : Matrix (Fin N) (Fin N) F)) i := by
  obtain ⟨q, -, hq, -⟩ := κ.exists_leviCompact_of_eq_mul B (x := g * k)
    (κ.parabolicPart B g) (mul_mem (κ.part_mem g) hk)
    (by rw [← mul_assoc, κ.parabolicPart_mul_part])
  rw [κ.flagGram_toFun_of_part_eq B (mul_mem (κ.part_mem g) hk) hq i, Units.val_mul,
    κ.part_val]

/-- `κ(x)` and `κ(x')` have the same flag Gram matrices only if `x' x⁻¹` lies in the standard
block parabolic. -/
theorem mul_inv_mem_parabolic_of_flagGram_eq {x x' : Langlands.GeneralLinear N F}
    (h : ∀ i, flagGram B (κ.toFun x) i = flagGram B (κ.toFun x') i) :
    x' * x⁻¹ ∈ B.parabolic F := by
  have hX := Matrix.mem_unitaryGroup_iff.mp (κ.mem x)
  have hX' := Matrix.mem_unitaryGroup_iff.mp (κ.mem x')
  rw [Matrix.star_eq_conjTranspose] at hX hX'
  have hbd := isBlockDiagonal_of_flagGram_eq hX hX' h
  have hu : κ.part x' * (κ.part x)⁻¹ ∈ B.parabolic F := by
    apply mem_parabolic_of_isBlockDiagonal
    rw [Units.val_mul, inv_val_eq_star (κ.part_mem x), κ.part_val, κ.part_val,
      Matrix.star_eq_conjTranspose]
    exact hbd
  have hsplit : x' * x⁻¹ = (κ.parabolicPart B x' : Langlands.GeneralLinear N F) *
      (κ.part x' * (κ.part x)⁻¹) * (κ.parabolicPart B x : Langlands.GeneralLinear N F)⁻¹ := by
    calc x' * x⁻¹ = ((κ.parabolicPart B x' : Langlands.GeneralLinear N F) * κ.part x') *
          ((κ.parabolicPart B x : Langlands.GeneralLinear N F) * κ.part x)⁻¹ := by
          rw [κ.parabolicPart_mul_part, κ.parabolicPart_mul_part]
      _ = _ := by group
  rw [hsplit]
  exact mul_mem (mul_mem (κ.parabolicPart B x').2 hu) (inv_mem (κ.parabolicPart B x).2)

/-- A polynomial in the flag coordinates of `κ(g)`. -/
def flagPolynomial (P : MvPolynomial (FlagIndex B) ℂ) (g : Langlands.GeneralLinear N F) : ℂ :=
  MvPolynomial.eval (fun α => (flagCoordinate B α (κ.toFun g) : ℂ)) P

theorem contDiffOn_flagCoordinate (α : FlagIndex B) :
    ContDiffOn ℝ ∞ (fun X => flagCoordinate B α (κ.toFun X)) {X | IsUnit X} := by
  obtain ⟨⟨i, j, l⟩, c⟩ := α
  have hent : ContDiffOn ℝ ∞ (fun X => flagGram B (κ.toFun X) i j l) {X | IsUnit X} := by
    simp only [flagGram_apply]
    exact ContDiffOn.sum fun a _ =>
      ((contDiff_star_field.comp_contDiffOn (κ.contDiffOn a j)).mul contDiffOn_const).mul
        (κ.contDiffOn a l)
  cases c
  · exact RCLike.reCLM.contDiff.comp_contDiffOn hent
  · exact RCLike.imCLM.contDiff.comp_contDiffOn hent

theorem contMDiff_flagPolynomial (P : MvPolynomial (FlagIndex B) ℂ) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (κ.flagPolynomial B P) := by
  refine contMDiff_of_contDiffOn (ψ := fun X =>
    MvPolynomial.eval (fun α => (flagCoordinate B α (κ.toFun X) : ℂ)) P) ?_ fun g => rfl
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiffOn_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p α hp =>
    have h2 : ContDiffOn ℝ ∞ (fun X => ((flagCoordinate B α (κ.toFun X) : ℝ) : ℂ))
        {X | IsUnit X} :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (κ.contDiffOn_flagCoordinate B α)
    simpa using hp.mul h2

theorem flagPolynomial_mul_left (P : MvPolynomial (FlagIndex B) ℂ)
    {p : Langlands.GeneralLinear N F} (hp : p ∈ B.parabolic F) (g : Langlands.GeneralLinear N F) :
    κ.flagPolynomial B P (p * g) = κ.flagPolynomial B P g := by
  simp only [flagPolynomial, flagCoordinate, κ.flagGram_toFun_mul_left B hp g]

theorem isTranslateFinite_flagCoordinate (α : FlagIndex B) :
    IsTranslateFinite (fun k : unitaryCompact F N => (k : Langlands.GeneralLinear N F))
      (fun g => (flagCoordinate B α (κ.toFun g) : ℂ)) := by
  unfold IsTranslateFinite
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun β : FlagIndex B =>
      fun g : Langlands.GeneralLinear N F => (flagCoordinate B β (κ.toFun g) : ℂ))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun β : FlagIndex B =>
      fun g : Langlands.GeneralLinear N F => (flagCoordinate B β (κ.toFun g) : ℂ)))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  have h := flagCoordinate_mul_right_mem B (fun g : Langlands.GeneralLinear N F => κ.toFun g)
    ((k : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) α
  have heq : (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
      (k : Langlands.GeneralLinear N F) fun g => (flagCoordinate B α (κ.toFun g) : ℂ)) =
      fun t : Langlands.GeneralLinear N F => (flagCoordinate B α (κ.toFun t *
        ((k : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F)) : ℂ) := by
    funext g
    rw [TranslateFinite.rightTranslation_apply]
    simp only [flagCoordinate, κ.flagGram_toFun_mul_unitary B k.2 g]
  show Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
      (k : Langlands.GeneralLinear N F) (fun g => (flagCoordinate B α (κ.toFun g) : ℂ)) ∈ _
  rw [heq]
  exact h

theorem isTranslateFinite_flagPolynomial (P : MvPolynomial (FlagIndex B) ℂ) :
    IsTranslateFinite (fun k : unitaryCompact F N => (k : Langlands.GeneralLinear N F))
      (κ.flagPolynomial B P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    convert isTranslateFinite_const (fun k : unitaryCompact F N =>
      (k : Langlands.GeneralLinear N F)) a using 1
    funext g
    simp [flagPolynomial]
  | add p q hp hq =>
    convert isTranslateFinite_add hp hq using 1
    funext g
    simp [flagPolynomial]
  | mul_X p α hp =>
    convert isTranslateFinite_mul hp (κ.isTranslateFinite_flagCoordinate B α) using 1
    funext g
    simp [flagPolynomial]

/-- Multiplying a `K`-finite vector of `I(π, s)` by a flag polynomial of `κ` stays in
`I(π, s)`. -/
theorem flagPolynomial_mul_mem_inducedKFinite {π : Blocks F B} {s : Fin B.length → ℂ}
    (P : MvPolynomial (FlagIndex B) ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite π s) : κ.flagPolynomial B P * f ∈ inducedKFinite π s :=
  mul_mem_inducedKFinite B (κ.contMDiff_flagPolynomial B P)
    (fun _ hp g => κ.flagPolynomial_mul_left B P hp g) (κ.isTranslateFinite_flagPolynomial B P) hf

end LeviTensor.CompactFactor

end Langlands.NormalizedIntertwining.Archimedean
