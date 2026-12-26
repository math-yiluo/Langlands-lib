import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviFactors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentExponent
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGradings
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBlockHeight
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The split part of archimedean classical Levi subgroups in block coordinates

For the standard Levi subgroup `M ≅ ∏_k GL_{width k}(K) × G₀` of real or complex `Sp_{2n}` or
`SO_{2n+1}` (`bcLeviEquiv`), the split part `𝔞` of the flag pair is identified with
`ℝ^{c.ends}`: `blockSplit x` is the real diagonal matrix with `x k` on the block `k`, `-x k` on
the dual block and `0` on the residual coordinates (`split_eq_blockSplit`), and its
exponential is the family of positive scalars `exp (x k)` in the blocks
(`bcLeviEquiv_posScalar`). The split coordinate of `(g, h)` is
`blockSplit (k ↦ log |det g_k| / ([K : ℝ] · width k))` (`splitCoord_bcLeviEquiv`), so
`(g, h)` lies in the zero Levi subgroup if and only if `|det g_k| = 1` for every `k`
(`bcLeviEquiv_mem_zeroLevi_iff`).

A representation on which `𝔞` acts by `exp ξ` is recovered from its restriction to the
zero Levi subgroup (`bc_action_eq`). In a Hilbert block model of such a nonzero representation,
the scalar `exp t` in block `k` acts on that factor by `exp (t ξ(blockSplit e_k))`
(`bc_block_action`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.Shimura.KottwitzDual SmoothModel
open scoped _root_.Matrix
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

section Label

variable {N : ℕ} {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G}

variable (K) in
/-- The real diagonal matrix with entry `φ (lab i)` at `i`. -/
def labelDiagonal (lab : Fin N → ℤ) (φ : ℤ → ℝ) : Matrix (Fin N) (Fin N) K :=
  Matrix.diagonal fun i => algebraMap ℝ K (φ (lab i))

/-- For an odd function `φ` of the labels, the diagonal matrix `φ ∘ lab` lies in the split
part of the flag pair of the labels. -/
theorem labelDiagonal_mem_splitPart (F : FormLie R) (lab : Fin N → ℤ)
    (hl : ∀ i, lab (F.p i) = -lab i) {φ : ℤ → ℝ} (hφ : ∀ l, φ (-l) = -φ l) :
    labelDiagonal K lab φ ∈ (F.flag lab hl).pair.splitPart := by
  let D := F.grading (fun i => φ (lab i)) (fun i => by rw [hl, hφ])
  rw [Grading.mem_split_iff]
  refine ⟨D.lie, D.fixed, fun Y _ hY => ?_⟩
  rw [(F.flag lab hl).regular, diagonal_commute_iff] at hY
  rw [labelDiagonal, diagonal_commute_iff]
  intro i j hij
  have h := (algebraMap ℝ K).injective (hY i j hij)
  have h' : lab i = lab j := by exact_mod_cast neg_inj.mp h
  rw [h']

/-- The split element of an odd function of the labels. -/
def labelSplit (F : FormLie R) (lab : Fin N → ℤ) (hl : ∀ i, lab (F.p i) = -lab i)
    (φ : ℤ → ℝ) (hφ : ∀ l, φ (-l) = -φ l) : (F.flag lab hl).pair.splitPart :=
  ⟨labelDiagonal K lab φ, labelDiagonal_mem_splitPart F lab hl hφ⟩

theorem toUnits_splitPartExp_labelSplit (F : FormLie R) (lab : Fin N → ℤ)
    (hl : ∀ i, lab (F.p i) = -lab i) (φ : ℤ → ℝ) (hφ : ∀ l, φ (-l) = -φ l) :
    ((R.toUnits ((F.flag lab hl).pair.splitPartExp (labelSplit F lab hl φ hφ) : G)) :
      Matrix (Fin N) (Fin N) K) =
      Matrix.diagonal fun i => algebraMap ℝ K (Real.exp (φ (lab i))) := by
  rw [ParabolicPair.coe_splitPartExp, R.coe_toUnits_exp]
  change NormedSpace.exp (labelDiagonal K lab φ) = _
  rw [labelDiagonal, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  exact (NormedSpace.map_exp (algebraMap ℝ K) (continuous_algebraMap _ _) _).symm

end Label

section Factors

universe u v w uM

variable {ι : Type*} (A : ι → Type u) [∀ k, Group (A k)] [∀ k, TopologicalSpace (A k)]
  (H : Type u) [Group H] [TopologicalSpace H] {M : Type uM} [Group M] [TopologicalSpace M]

theorem LeviFactor.optionEquiv_mulSingle [DecidableEq ι] (k : ι) (h : A k) :
    LeviFactor.optionEquiv A H (Pi.mulSingle (some k) h) = (Pi.mulSingle k h, 1) := by
  refine Prod.ext (funext fun k' => ?_) ?_
  · by_cases e : k' = k
    · subst e
      exact (Pi.mulSingle_eq_same (M := LeviFactor A H) (some k') (h : LeviFactor A H (some k'))).trans
        (Pi.mulSingle_eq_same (M := A) k' h).symm
    · exact (Pi.mulSingle_eq_of_ne (M := LeviFactor A H) ((Option.some_injective _).ne e)
        (h : LeviFactor A H (some k))).trans (Pi.mulSingle_eq_of_ne (M := A) e h).symm
  · exact Pi.mulSingle_eq_of_ne (M := LeviFactor A H) (Option.some_ne_none k).symm
      (h : LeviFactor A H (some k))

variable {A H}

/-- In a Hilbert block model of a nonzero representation `π`, if an element of the
`k`-th block acts on `π` by a scalar, it acts on `τ k` by the same scalar. -/
theorem IsHilbertBlockModel.block_action_eq_smul [Fintype ι] [DecidableEq ι]
    {e : ((∀ k, A k) × H) ≃ₜ* M} {π : HilbertRepresentation.{uM, w} M} [Nontrivial π.Space]
    {τ : ∀ k, HilbertRepresentation.{u, v} (A k)} {σ : HilbertRepresentation.{u, v} H}
    (hm : IsHilbertBlockModel A H e π τ σ) (k : ι) (h : A k) (c : ℂ)
    (hπ : ∀ x, π.action (e (Pi.mulSingle k h, 1)) x = c • x) (z : (τ k).Space) :
    (τ k).action h z = c • z := by
  obtain ⟨R⟩ := hm
  have : Nontrivial (leviPullback A H e π).Space := ‹Nontrivial π.Space›
  refine R.factor_action_eq_smul (some k) h c (fun x => ?_) z
  change π.action (e (LeviFactor.optionEquiv A H (Pi.mulSingle (some k) h))) x = c • x
  rw [LeviFactor.optionEquiv_mulSingle]
  exact hπ x

end Factors

section BC

open SplitBC SplitBC.LeviBlocks

variable (b : Family) (n : ℕ) (K : Type*) [RCLike K] [IsModuleTopology ℝ (Mat b n K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat b n K)).IsPositive)
  (c : EvenOrthogonal.Cuts n)

variable {n} in
/-- The odd function of the labels of the cuts `c` with value `x k` on the label of the
block `k`. -/
def blockLabel (c : EvenOrthogonal.Cuts n) (x : c.ends → ℝ) (l : ℤ) : ℝ :=
  ∑ k, x k * ((if key c k = l then 1 else 0) - (if key c k = -l then 1 else 0))

variable {n}

theorem blockLabel_neg (x : c.ends → ℝ) (l : ℤ) : blockLabel c x (-l) = -blockLabel c x l := by
  simp only [blockLabel, neg_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem blockLabel_key (x : c.ends → ℝ) (k : c.ends) : blockLabel c x (key c k) = x k := by
  rw [blockLabel, Finset.sum_eq_single k]
  · have : ¬ key c k = -key c k := by have := key_neg c k.2; omega
    simp [this]
  · intro k' _ hk'
    have h1 : ¬ key c k' = key c k := fun e =>
      hk' (Subtype.ext (key_injective c k'.2 k.2 e))
    have h2 : ¬ key c k' = -key c k := by
      have := key_neg c k.2
      have := key_neg c k'.2
      omega
    simp [h1, h2]
  · simp

theorem blockLabel_zero (x : c.ends → ℝ) : blockLabel c x 0 = 0 := by
  have h := blockLabel_neg c x 0
  rw [neg_zero] at h
  linarith

theorem blockLabel_add (x y : c.ends → ℝ) (l : ℤ) :
    blockLabel c (x + y) l = blockLabel c x l + blockLabel c y l := by
  simp only [blockLabel, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem blockLabel_smul (a : ℝ) (x : c.ends → ℝ) (l : ℤ) :
    blockLabel c (a • x) l = a * blockLabel c x l := by
  simp only [blockLabel, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

variable (n)

/-- The split element of the standard Levi subgroup with entry `x k` on the block `k`, `-x k`
on the dual block and `0` on the residual coordinates. -/
def blockSplit : (c.ends → ℝ) →ₗ[ℝ] (bcStandard b n K hp c).pair.splitPart where
  toFun x := labelSplit (bcLie b n K hp) (cutLabel b c) (cutLabel_isSelfDual c) (blockLabel c x)
    (blockLabel_neg c x)
  map_add' x y := Subtype.ext (by
    change labelDiagonal K _ _ = labelDiagonal K _ _ + labelDiagonal K _ _
    simp only [labelDiagonal, blockLabel_add, map_add, Matrix.diagonal_add])
  map_smul' a x := Subtype.ext (by
    change labelDiagonal K _ _ = a • labelDiagonal K _ _
    simp only [labelDiagonal, blockLabel_smul, map_mul]
    rw [Algebra.smul_def, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul_diagonal]
    rfl)

theorem coe_blockSplit (x : c.ends → ℝ) :
    ((blockSplit b n K hp c x : Mat b n K)) =
      Matrix.diagonal fun i => algebraMap ℝ K (blockLabel c x (cutLabel b c i)) := rfl

variable {b n K}

/-- The positive real scalar matrix `exp t` in `GL_w(K)`. -/
def posScalar (w : ℕ) (K : Type*) [RCLike K] (t : ℝ) : Matrix.GeneralLinearGroup (Fin w) K :=
  Units.map (algebraMap ℝ (Matrix (Fin w) (Fin w) K)).toMonoidHom
    (Units.mk0 (Real.exp t) (Real.exp_pos t).ne')

theorem coe_posScalar (w : ℕ) (t : ℝ) :
    ((posScalar w K t : Matrix.GeneralLinearGroup (Fin w) K) : Matrix (Fin w) (Fin w) K) =
      Matrix.diagonal fun _ => algebraMap ℝ K (Real.exp t) := by
  rw [posScalar, Units.coe_map]
  rfl

theorem posScalar_add (w : ℕ) (s t : ℝ) :
    posScalar w K (s + t) = posScalar w K s * posScalar w K t := by
  apply Units.ext
  rw [Units.val_mul, coe_posScalar, coe_posScalar, coe_posScalar, Matrix.diagonal_mul_diagonal,
    Real.exp_add, map_mul]

theorem posScalar_zero (w : ℕ) : posScalar w K 0 = 1 := by
  apply Units.ext
  rw [coe_posScalar, Real.exp_zero, map_one, Units.val_one, Matrix.diagonal_one]

theorem posScalar_inv (w : ℕ) (t : ℝ) : (posScalar w K t)⁻¹ = posScalar w K (-t) := by
  rw [eq_comm, eq_inv_iff_mul_eq_one, ← posScalar_add, neg_add_cancel, posScalar_zero]

variable (b n K)

/-- The family of positive scalar blocks `exp (x k)` is the exponential of the split element
`blockSplit x`. -/
theorem bcLeviEquiv_posScalar (x : c.ends → ℝ) :
    bcLeviEquiv b n K hp c (fun k => posScalar (c.width k) K (x k), 1) =
      (bcStandard b n K hp c).pair.splitPartExp (blockSplit b n K hp c x) := by
  have h := toUnits_splitPartExp_labelSplit (bcLie b n K hp) (cutLabel b c)
    (cutLabel_isSelfDual c) (blockLabel c x) (blockLabel_neg c x)
  refine Subtype.ext (Subtype.ext (Units.ext ((?_ : _ = Matrix.diagonal _).trans h.symm)))
  change (leviHom b c K (fun k => posScalar (c.width k) K (x k), 1) :
    Matrix (Index b n) (Index b n) K) = _
  ext i j
  obtain ⟨u, rfl⟩ := cellPos_surjective c i
  obtain ⟨v, rfl⟩ := cellPos_surjective c j
  rw [leviHom_apply, Matrix.diagonal_apply, cutLabel_cellPos]
  simp only [(cellPos_injective c).eq_iff]
  rcases u with ⟨k, i⟩ | y | ⟨k, i⟩ <;> rcases v with ⟨k', j⟩ | y' | ⟨k', j⟩
  · rw [coordMatrix_inl]
    by_cases hk : k = k'
    · subst hk
      rw [cellMatrix_apply_eq]
      rw [coe_posScalar, Matrix.diagonal_apply]
      simp only [coordLabel, blockLabel_key, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq,
        true_and]
    · rw [cellMatrix_apply_ne c _ hk, ite_eq_right]
      intro he
      exact hk (congrArg Sigma.fst (Sum.inl_injective he))
  · rw [ite_eq_right (by simp)]
    rfl
  · rw [ite_eq_right (by simp)]
    rfl
  · rw [ite_eq_right (by simp)]
    rfl
  · rw [coordMatrix_mid, Units.val_one, Matrix.one_apply]
    simp only [coordLabel, blockLabel_zero, Real.exp_zero, map_one, Sum.inr.injEq,
      Sum.inl.injEq]
  · rw [ite_eq_right (by simp)]
    rfl
  · rw [ite_eq_right (by simp)]
    rfl
  · rw [ite_eq_right (by simp)]
    rfl
  · rw [coordMatrix_inr]
    by_cases hk : k = k'
    · subst hk
      rw [cellMatrix_apply_eq, Pi.inv_apply]
      rw [posScalar_inv, coe_posScalar, Matrix.diagonal_apply]
      simp only [coordLabel, blockLabel_neg, blockLabel_key, Sum.inr.injEq, Sigma.mk.inj_iff,
        heq_eq_eq, true_and, eq_comm]
    · rw [cellMatrix_apply_ne c _ (Ne.symm hk), ite_eq_right]
      intro he
      exact hk (congrArg Sigma.fst (Sum.inr_injective (Sum.inr_injective he)))

/-- The diagonal of a split element is odd under the reflection `i ↦ i.rev`. -/
theorem split_diag_rev (X : (bcStandard b n K hp c).pair.splitPart) (i : Index b n) :
    (X : Mat b n K) i.rev i.rev = -(X : Mat b n K) i i := by
  have h := ((bcLie b n K hp).mem X).mp ((bcStandard b n K hp c).pair.splitPart_le X.2) i i
  change (X : Mat b n K) i.rev i.rev * _ + _ * (X : Mat b n K) i i = 0 at h
  rw [mul_comm, ← mul_add] at h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left (Units.ne_zero _))

/-- The diagonal entries of a split element are real. -/
theorem split_diag_re (X : (bcStandard b n K hp c).pair.splitPart) (i : Index b n) :
    algebraMap ℝ K (RCLike.re ((X : Mat b n K) i i)) = (X : Mat b n K) i i := by
  have h := (bcStandard b n K hp c).pair.dagger_eq X X.2
  rw [(bcLie b n K hp).dagger] at h
  exact RCLike.conj_eq_iff_re.mp (congrArg (fun A : Mat b n K => A i i) h)

variable {n} in
theorem width_pos (k : c.ends) : 0 < c.width k :=
  Nat.sub_pos_of_lt (start_lt c k)

/-- Every split element of the standard Levi subgroup is `blockSplit x`, where `x k` is the
common real diagonal entry on the block `k`. -/
theorem split_eq_blockSplit (X : (bcStandard b n K hp c).pair.splitPart) :
    X = blockSplit b n K hp c (fun k => RCLike.re ((X : Mat b n K)
      (blockPos b c k ⟨0, width_pos c k⟩) (blockPos b c k ⟨0, width_pos c k⟩))) := by
  have hs := bc_scalar K b n hp (cutLabel b c) (cutLabel_isSelfDual c) X X.2
  have hblock : ∀ (k : c.ends) (i : Fin (c.width k)),
      (X : Mat b n K) (blockPos b c k i) (blockPos b c k i) =
        algebraMap ℝ K (RCLike.re ((X : Mat b n K)
          (blockPos b c k ⟨0, width_pos c k⟩) (blockPos b c k ⟨0, width_pos c k⟩))) := by
    intro k i
    rw [split_diag_re]
    exact hs.2 _ _ (by rw [cutLabel_blockPos, cutLabel_blockPos])
  apply Subtype.ext
  rw [coe_blockSplit]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    obtain ⟨u, rfl⟩ := cellPos_surjective c i
    rw [cutLabel_cellPos]
    rcases u with ⟨k, i⟩ | y | ⟨k, i⟩
    · exact (hblock k i).trans (by rw [coordLabel, blockLabel_key])
    · have h1 := split_diag_rev b n K hp c X (middlePos b c y)
      have h2 := hs.2 (middlePos b c y).rev (middlePos b c y)
        (by rw [cutLabel_isSelfDual c, cutLabel_middlePos, neg_zero])
      change (X : Mat b n K) (middlePos b c y) (middlePos b c y) = _
      rw [coordLabel, blockLabel_zero, map_zero]
      rw [h2] at h1
      have h3 : (2 : K) * (X : Mat b n K) (middlePos b c y) (middlePos b c y) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
    · change (X : Mat b n K) (blockPos b c k i).rev (blockPos b c k i).rev = _
      rw [split_diag_rev, hblock, coordLabel, blockLabel_neg, blockLabel_key, map_neg]
  · rw [hs.1 hij, Matrix.diagonal_apply_ne _ hij]

universe w v

/-- In a Hilbert block model of a nonzero representation `π` of the standard Levi subgroup on which
the split part acts by the character `exp ξ`, the positive scalar `exp t` of the block `k`
acts on the block representation `τ k` by `exp (t ξ(e_k))`, where `e_k = blockSplit (δ_k)`. -/
theorem bc_block_action
    {π : HilbertRepresentation.{_, w} (bcStandard b n K hp c).pair.leviSubgroup}
    [Nontrivial π.Space]
    {τ : ∀ k : c.ends,
      HilbertRepresentation.{_, v} (Matrix.GeneralLinearGroup (Fin (c.width k)) K)}
    {σ : HilbertRepresentation.{_, v} (points b (n - c.last) K)}
    (hm : IsHilbertBlockModel _ _ (bcLeviEquiv b n K hp c) π τ σ)
    {ξ : (bcStandard b n K hp c).pair.ComplexDual} (hξ : Component.SplitAction π ξ)
    (k : c.ends) (t : ℝ) (z : (τ k).Space) :
    (τ k).action (posScalar (c.width k) K t) z =
      Complex.exp (t * ξ (blockSplit b n K hp c (Pi.single k 1))) • z := by
  refine hm.block_action_eq_smul k _ _ (fun v => ?_) z
  have he : ((Pi.mulSingle k (posScalar (c.width k) K t) : c.Blocks K),
      (1 : points b (n - c.last) K)) =
      ((fun k' => posScalar (c.width k') K ((Pi.single k t : c.ends → ℝ) k')), 1) := by
    refine Prod.ext (funext fun k' => ?_) rfl
    change (Pi.mulSingle k (posScalar (c.width k) K t) : c.Blocks K) k' =
      posScalar (c.width k') K ((Pi.single k t : c.ends → ℝ) k')
    by_cases e : k' = k
    · subst e
      rw [Pi.mulSingle_eq_same, Pi.single_eq_same]
    · rw [Pi.mulSingle_eq_of_ne e, Pi.single_eq_of_ne e, posScalar_zero]
  have hs : (Pi.single k t : c.ends → ℝ) = t • Pi.single k 1 := by
    ext k'
    by_cases e : k' = k
    · subst e
      simp
    · simp [Pi.single_eq_of_ne e]
  rw [he, bcLeviEquiv_posScalar, hξ, hs, map_smul, map_smul, Complex.real_smul]

/-- The split coordinate of an element `(g, h)` of the standard Levi subgroup has entry
`log |det g_k| / (d · width k)` on the block `k`, where `|·|` is the normalized absolute
value of `K` and `d = [K : ℝ]`. -/
theorem splitCoord_bcLeviEquiv (g : c.Blocks K) (h : points b (n - c.last) K) :
    (bcStandard b n K hp c).pair.splitCoord (bcLeviEquiv b n K hp c (g, h)) =
      blockSplit b n K hp c (fun k =>
        Real.log (localAbs ((g k : Matrix (Fin (c.width k)) (Fin (c.width k)) K).det)) /
          ((Module.finrank ℝ K : ℝ) * c.width k)) := by
  refine (split_eq_blockSplit b n K hp c _).trans (congrArg _ (funext fun k => ?_))
  let B := (bcStandard b n K hp c).labelBlock (bc_scalar K b n hp (cutLabel b c)
    (cutLabel_isSelfDual c)) (blockPos b c k ⟨0, width_pos c k⟩)
  rw [B.splitCoord_apply (bcLie b n K hp).dagger, RCLike.ofReal_re]
  let e : Fin (c.width k) ≃ B.indices := Equiv.ofBijective
    (fun i => ⟨blockPos b c k i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [cutLabel_blockPos, cutLabel_blockPos]⟩⟩)
    ⟨fun i j hij => blockPos_injective' c k (congrArg Subtype.val hij), fun x => by
      obtain ⟨i, hi⟩ := exists_blockPos_of_cutLabel c
        ((Finset.mem_filter.mp x.2).2.trans (cutLabel_blockPos c k _))
      exact ⟨i, Subtype.ext hi⟩⟩
  have hcard : B.indices.card = c.width k := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hdet : (B.determinant (bcLeviEquiv b n K hp c (g, h)) : K) =
      (g k : Matrix (Fin (c.width k)) (Fin (c.width k)) K).det := by
    rw [FlagPair.SplitBlock.determinant_val, ← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext i j
    exact leviHom_blockPos c g (h : GeneralLinear (size b (n - c.last)) K) k i j
  rw [hdet, hcard]

/-- An element `(g, h)` of the standard Levi subgroup lies in the zero Levi subgroup if and
only if every block `g_k` has determinant of absolute value `1`. -/
theorem bcLeviEquiv_mem_zeroLevi_iff (g : c.Blocks K) (h : points b (n - c.last) K) :
    ((bcLeviEquiv b n K hp c (g, h) : (bcStandard b n K hp c).pair.leviSubgroup) :
        points b n K) ∈ (bcStandard b n K hp c).pair.zeroLeviSubgroup ↔
      ∀ k, localAbs ((g k : Matrix (Fin (c.width k)) (Fin (c.width k)) K).det) = 1 := by
  have hz : ((bcLeviEquiv b n K hp c (g, h) : (bcStandard b n K hp c).pair.leviSubgroup) :
        points b n K) ∈ (bcStandard b n K hp c).pair.zeroLeviSubgroup ↔
      (bcStandard b n K hp c).pair.splitCoord (bcLeviEquiv b n K hp c (g, h)) = 0 := by
    refine ⟨(bcStandard b n K hp c).pair.splitCoord_of_mem, fun he => ?_⟩
    have hm := (bcStandard b n K hp c).pair.mul_splitPartExp_inv_mem (bcLeviEquiv b n K hp c (g, h))
    rwa [he, (bcStandard b n K hp c).pair.splitPartExp_zero, inv_one, mul_one] at hm
  rw [hz, splitCoord_bcLeviEquiv]
  constructor
  · intro h0 k
    have h1 := congrArg (fun X : (bcStandard b n K hp c).pair.splitPart =>
      (X : Mat b n K) (blockPos b c k ⟨0, width_pos c k⟩) (blockPos b c k ⟨0, width_pos c k⟩)) h0
    simp only [coe_blockSplit, Matrix.diagonal_apply_eq, cutLabel_blockPos, blockLabel_key,
      ZeroMemClass.coe_zero, Matrix.zero_apply, map_eq_zero_iff _ (algebraMap ℝ K).injective] at h1
    have hw : (0 : ℝ) < (Module.finrank ℝ K : ℝ) * c.width k := by
      have := width_pos c k
      have : 0 < Module.finrank ℝ K := Module.finrank_pos
      positivity
    rw [div_eq_zero_iff, or_iff_left hw.ne'] at h1
    exact Real.eq_one_of_pos_of_log_eq_zero (localAbs_pos (Matrix.GeneralLinearGroup.det (g k)))
      h1
  · intro h1
    have h2 : (fun k => Real.log (localAbs ((g k : Matrix (Fin (c.width k)) (Fin (c.width k))
        K).det)) / ((Module.finrank ℝ K : ℝ) * c.width k)) = 0 := by
      funext k
      rw [h1 k, Real.log_one, zero_div]
      rfl
    rw [h2, map_zero]

/-- The coefficient formula `ξ (blockSplit x) = ∑_k x_k ξ(e_k)`. -/
theorem apply_blockSplit (ξ : (bcStandard b n K hp c).pair.ComplexDual) (x : c.ends → ℝ) :
    ξ (blockSplit b n K hp c x) = ∑ k, (x k : ℂ) * ξ (blockSplit b n K hp c (Pi.single k 1)) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (Pi.single k (x k) : c.ends → ℝ) = x k • Pi.single k 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul, Complex.real_smul]

/-- Reconstruction of a representation of the standard Levi subgroup with split character
`exp ξ` from its restriction to the zero Levi subgroup, in the block coordinates. -/
theorem bc_action_eq
    {π : HilbertRepresentation.{_, w} (bcStandard b n K hp c).pair.leviSubgroup}
    {ξ : (bcStandard b n K hp c).pair.ComplexDual} (hξ : Component.SplitAction π ξ)
    (g : c.Blocks K) (h : points b (n - c.last) K) (x : π.Space) :
    π.action (bcLeviEquiv b n K hp c (g, h)) x =
      Complex.exp (∑ k, ((Real.log (localAbs ((g k : Matrix (Fin (c.width k)) (Fin (c.width k))
          K).det)) / ((Module.finrank ℝ K : ℝ) * c.width k) : ℝ) : ℂ) *
          ξ (blockSplit b n K hp c (Pi.single k 1))) •
        (Component.onZero π).action
          ((bcStandard b n K hp c).pair.zeroLeviPart (bcLeviEquiv b n K hp c (g, h))) x := by
  rw [hξ.action, splitCoord_bcLeviEquiv]
  exact congrArg (fun s : ℂ => Complex.exp s • (Component.onZero π).action
    ((bcStandard b n K hp c).pair.zeroLeviPart (bcLeviEquiv b n K hp c (g, h))) x)
    (apply_blockSplit b n K hp c ξ _)

end BC

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
