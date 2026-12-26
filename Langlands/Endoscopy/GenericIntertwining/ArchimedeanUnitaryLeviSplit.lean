import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviSplit

/-!
# The split part of archimedean unitary Levi subgroups in block coordinates

For the standard Levi subgroup `M ≅ ∏_k GL_{width k}(ℂ) × U_{size b (n - c.last)}` of the
quasi-split real unitary group (`unitaryLeviEquiv`), the split part `𝔞` of the flag pair is
identified with `ℝ^{c.ends}`: `unitaryBlockSplit x` is the real diagonal matrix with `x k` on
the block `k`, `-x k` on the dual block and `0` on the residual coordinates
(`split_eq_unitaryBlockSplit`), and its exponential is the family of positive scalars
`exp (x k)` in the blocks (`unitaryLeviEquiv_posScalar`). The split coordinate of `(g, h)` is
`unitaryBlockSplit (k ↦ log |det g_k|_ℂ / (2 · width k))`, where `|z|_ℂ = |z|²` is the
normalized absolute value of `ℂ` (`splitCoord_unitaryLeviEquiv`), so `(g, h)` lies in the zero
Levi subgroup if and only if `|det g_k| = 1` for every `k` (`unitaryLeviEquiv_mem_zeroLevi_iff`).

For a representation on which `𝔞` acts by `exp ξ`, the scalar `exp t` of the block `k` acts on
the block factor of a Hilbert block model by `exp (t ξ(unitaryBlockSplit e_k))`
(`unitary_block_action`), and the representation is recovered from its restriction to the zero
Levi subgroup (`unitary_action_eq`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SmoothModel
open Langlands.Endoscopy.Real (conjAe_mul_self)
open SplitBC SplitBC.LeviBlocks
open scoped _root_.Matrix

section UnitarySplit

variable (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)

/-- The split element of the standard unitary Levi subgroup with entry `x k` on the block `k`,
`-x k` on the dual block and `0` on the residual coordinates. -/
def unitaryBlockSplit : (c.ends → ℝ) →ₗ[ℝ] (unitaryStandard b c).pair.splitPart where
  toFun x := labelSplit (unitaryLie (size b n)) (cutLabel b c) (cutLabel_isSelfDual c)
    (blockLabel c x) (blockLabel_neg c x)
  map_add' x y := Subtype.ext (by
    change labelDiagonal ℂ _ _ = labelDiagonal ℂ _ _ + labelDiagonal ℂ _ _
    simp only [labelDiagonal, blockLabel_add, map_add, Matrix.diagonal_add])
  map_smul' a x := Subtype.ext (by
    change labelDiagonal ℂ _ _ = a • labelDiagonal ℂ _ _
    simp only [labelDiagonal, blockLabel_smul, map_mul]
    rw [Algebra.smul_def, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul_diagonal]
    rfl)

theorem coe_unitaryBlockSplit (x : c.ends → ℝ) :
    ((unitaryBlockSplit b c x : Matrix (Index b n) (Index b n) ℂ)) =
      Matrix.diagonal fun i => algebraMap ℝ ℂ (blockLabel c x (cutLabel b c i)) := rfl

/-- The diagonal entries of a split element are real. -/
theorem unitary_split_diag_re (X : (unitaryStandard b c).pair.splitPart) (i : Index b n) :
    algebraMap ℝ ℂ (RCLike.re ((X : Matrix (Index b n) (Index b n) ℂ) i i)) =
      (X : Matrix (Index b n) (Index b n) ℂ) i i := by
  have h := (unitaryStandard b c).pair.dagger_eq X X.2
  rw [(unitaryLie (size b n)).dagger] at h
  exact RCLike.conj_eq_iff_re.mp
    (congrArg (fun A : Matrix (Index b n) (Index b n) ℂ => A i i) h)

/-- The diagonal of a split element is odd under the reflection `i ↦ i.rev`. -/
theorem unitary_split_diag_rev (X : (unitaryStandard b c).pair.splitPart) (i : Index b n) :
    (X : Matrix (Index b n) (Index b n) ℂ) i.rev i.rev =
      -(X : Matrix (Index b n) (Index b n) ℂ) i i := by
  have h := ((unitaryLie (size b n)).mem X).mp ((unitaryStandard b c).pair.splitPart_le X.2) i i
  have hr : Complex.conjAe ((X : Matrix (Index b n) (Index b n) ℂ) i.rev i.rev) =
      (X : Matrix (Index b n) (Index b n) ℂ) i.rev i.rev := by
    rw [← unitary_split_diag_re b c X i.rev]
    exact Complex.conjAe.commutes _
  change Complex.conjAe ((X : Matrix (Index b n) (Index b n) ℂ) i.rev i.rev) * _ + _ *
    (X : Matrix (Index b n) (Index b n) ℂ) i i = 0 at h
  rw [hr, mul_comm, ← mul_add] at h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left (Units.ne_zero _))

/-- Every split element of the standard unitary Levi subgroup is `unitaryBlockSplit x`, where
`x k` is the common real diagonal entry on the block `k`. -/
theorem split_eq_unitaryBlockSplit (X : (unitaryStandard b c).pair.splitPart) :
    X = unitaryBlockSplit b c (fun k => RCLike.re ((X : Matrix (Index b n) (Index b n) ℂ)
      (blockPos b c k ⟨0, width_pos c k⟩) (blockPos b c k ⟨0, width_pos c k⟩))) := by
  have hs := unitary_scalar (cutLabel b c) (cutLabel_isSelfDual c) X X.2
  have hblock : ∀ (k : c.ends) (i : Fin (c.width k)),
      (X : Matrix (Index b n) (Index b n) ℂ) (blockPos b c k i) (blockPos b c k i) =
        algebraMap ℝ ℂ (RCLike.re ((X : Matrix (Index b n) (Index b n) ℂ)
          (blockPos b c k ⟨0, width_pos c k⟩) (blockPos b c k ⟨0, width_pos c k⟩))) := by
    intro k i
    rw [unitary_split_diag_re]
    exact hs.2 _ _ (by rw [cutLabel_blockPos, cutLabel_blockPos])
  apply Subtype.ext
  rw [coe_unitaryBlockSplit]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    obtain ⟨u, rfl⟩ := cellPos_surjective c i
    rw [cutLabel_cellPos]
    rcases u with ⟨k, i⟩ | y | ⟨k, i⟩
    · exact (hblock k i).trans (by rw [coordLabel, blockLabel_key])
    · have h1 := unitary_split_diag_rev b c X (middlePos b c y)
      have h2 := hs.2 (middlePos b c y).rev (middlePos b c y)
        (by rw [cutLabel_isSelfDual c, cutLabel_middlePos, neg_zero])
      change (X : Matrix (Index b n) (Index b n) ℂ) (middlePos b c y) (middlePos b c y) = _
      rw [coordLabel, blockLabel_zero, map_zero]
      rw [h2] at h1
      have h3 : (2 : ℂ) * (X : Matrix (Index b n) (Index b n) ℂ) (middlePos b c y)
          (middlePos b c y) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
    · change (X : Matrix (Index b n) (Index b n) ℂ) (blockPos b c k i).rev
        (blockPos b c k i).rev = _
      rw [unitary_split_diag_rev, hblock, coordLabel, blockLabel_neg, blockLabel_key, map_neg]
  · rw [hs.1 hij, Matrix.diagonal_apply_ne _ hij]

end UnitarySplit

section UnitaryZero

variable (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)

/-- The family of positive scalar blocks `exp (x k)` is the exponential of the split element
`unitaryBlockSplit x`. -/
theorem unitaryLeviEquiv_posScalar (x : c.ends → ℝ) :
    unitaryLeviEquiv b c (fun k => posScalar (c.width k) ℂ (x k), 1) =
      (unitaryStandard b c).pair.splitPartExp (unitaryBlockSplit b c x) := by
  have h := toUnits_splitPartExp_labelSplit (unitaryLie (size b n)) (cutLabel b c)
    (cutLabel_isSelfDual c) (blockLabel c x) (blockLabel_neg c x)
  refine Subtype.ext (Subtype.ext (Units.ext ((?_ : _ = Matrix.diagonal _).trans h.symm)))
  change (QuasiSplitUnitary.Levi.insertBlocks Complex.conjAe conjAe_mul_self b c
    ((fun k => posScalar (c.width k) ℂ (x k)), (1 : GeneralLinear (size b (n - c.last)) ℂ)) :
      Matrix (Index b n) (Index b n) ℂ) = _
  ext i j
  by_cases hij : cutLabel b c i = cutLabel b c j
  swap
  · rw [QuasiSplitUnitary.Levi.insertBlocks_diagonal _ _ _ _ _ i j hij,
      Matrix.diagonal_apply_ne _ (fun e => hij (congrArg _ e))]
  obtain ⟨u, rfl⟩ := cellPos_surjective c i
  obtain ⟨v, rfl⟩ := cellPos_surjective c j
  rw [Matrix.diagonal_apply, cutLabel_cellPos]
  rw [cutLabel_cellPos, cutLabel_cellPos] at hij
  simp only [(cellPos_injective c).eq_iff]
  rcases u with ⟨k, i⟩ | y | ⟨k, i⟩ <;> rcases v with ⟨k', j⟩ | y' | ⟨k', j⟩
  · have hk : k = k' := Subtype.ext (key_injective c k.2 k'.2 hij)
    subst hk
    change QuasiSplitUnitary.Levi.insertBlocks Complex.conjAe conjAe_mul_self b c _
      (blockPos b c k i) (blockPos b c k j) = _
    rw [QuasiSplitUnitary.Levi.insertBlocks_left]
    change (posScalar (c.width k) ℂ (x k) : Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ) i j = _
    rw [coe_posScalar, Matrix.diagonal_apply]
    simp only [coordLabel, blockLabel_key, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  · exfalso
    have := key_neg c k.2
    change key c k = 0 at hij
    omega
  · exfalso
    have := key_neg c k.2
    have := key_neg c k'.2
    change key c k = -key c k' at hij
    omega
  · exfalso
    have := key_neg c k'.2
    change 0 = key c k' at hij
    omega
  · change QuasiSplitUnitary.Levi.insertBlocks Complex.conjAe conjAe_mul_self b c _
      (middlePos b c y) (middlePos b c y') = _
    rw [QuasiSplitUnitary.Levi.insertBlocks_middle]
    change ((1 : GeneralLinear (size b (n - c.last)) ℂ) :
      Matrix (Index b (n - c.last)) (Index b (n - c.last)) ℂ) y y' = _
    rw [Units.val_one, Matrix.one_apply]
    simp only [coordLabel, blockLabel_zero, Real.exp_zero, map_one, Sum.inr.injEq,
      Sum.inl.injEq]
  · exfalso
    have := key_neg c k'.2
    change 0 = -key c k' at hij
    omega
  · exfalso
    have := key_neg c k.2
    have := key_neg c k'.2
    change -key c k = key c k' at hij
    omega
  · exfalso
    have := key_neg c k.2
    change -key c k = 0 at hij
    omega
  · have hk : k = k' := Subtype.ext (key_injective c k.2 k'.2 (neg_inj.mp hij))
    subst hk
    change QuasiSplitUnitary.Levi.insertBlocks Complex.conjAe conjAe_mul_self b c _
      (blockPos b c k i).rev (blockPos b c k j).rev = _
    rw [QuasiSplitUnitary.Levi.insertBlocks_right]
    change (-1 : ℂ) ^ (blockPos b c k i).rev.val * (-1 : ℂ) ^ (blockPos b c k j).rev.val *
      Complex.conjAe ((((posScalar (c.width k) ℂ (x k))⁻¹ : Matrix.GeneralLinearGroup
        (Fin (c.width k)) ℂ) : Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ) j i) = _
    rw [posScalar_inv, coe_posScalar, Matrix.diagonal_apply]
    by_cases e : i = j
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl, Complex.conjAe.commutes, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_mul]
      simp only [coordLabel, blockLabel_neg, blockLabel_key]
    · rw [ite_eq_right (fun e' => e e'.symm), ite_eq_right (by simp [e]), map_zero, mul_zero]

/-- The split coordinate of an element `(g, h)` of the standard unitary Levi subgroup has entry
`log |det g_k|_ℂ / (2 · width k)` on the block `k`, where `|z|_ℂ = |z|²` is the normalized
absolute value of `ℂ`. -/
theorem splitCoord_unitaryLeviEquiv (g : c.Blocks ℂ)
    (h : QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last))) :
    (unitaryStandard b c).pair.splitCoord (unitaryLeviEquiv b c (g, h)) =
      unitaryBlockSplit b c (fun k =>
        Real.log (localAbs ((g k : Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ).det)) /
          (2 * c.width k)) := by
  refine (split_eq_unitaryBlockSplit b c _).trans (congrArg _ (funext fun k => ?_))
  let B := (unitaryStandard b c).labelBlock (unitary_scalar (cutLabel b c)
    (cutLabel_isSelfDual c)) (blockPos b c k ⟨0, width_pos c k⟩)
  rw [B.splitCoord_apply (unitaryLie (size b n)).dagger, RCLike.ofReal_re]
  let e : Fin (c.width k) ≃ B.indices := Equiv.ofBijective
    (fun i => ⟨blockPos b c k i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [cutLabel_blockPos, cutLabel_blockPos]⟩⟩)
    ⟨fun i j hij => blockPos_injective' c k (congrArg Subtype.val hij), fun x => by
      obtain ⟨i, hi⟩ := exists_blockPos_of_cutLabel c
        ((Finset.mem_filter.mp x.2).2.trans (cutLabel_blockPos c k _))
      exact ⟨i, Subtype.ext hi⟩⟩
  have hcard : B.indices.card = c.width k := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hdet : (B.determinant (unitaryLeviEquiv b c (g, h)) : ℂ) =
      (g k : Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ).det := by
    rw [FlagPair.SplitBlock.determinant_val, ← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext i j
    exact QuasiSplitUnitary.Levi.insertBlocks_left Complex.conjAe conjAe_mul_self b c
      (g, (h : GeneralLinear (size b (n - c.last)) ℂ)) k i j
  rw [hdet, hcard, Complex.finrank_real_complex, Nat.cast_ofNat]

/-- An element `(g, h)` of the standard unitary Levi subgroup lies in the zero Levi subgroup if
and only if every block `g_k` has determinant of absolute value `1`. -/
theorem unitaryLeviEquiv_mem_zeroLevi_iff (g : c.Blocks ℂ)
    (h : QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last))) :
    ((unitaryLeviEquiv b c (g, h) : (unitaryStandard b c).pair.leviSubgroup) :
        QuasiSplitUnitary.groupOf Complex.conjAe (size b n)) ∈
        (unitaryStandard b c).pair.zeroLeviSubgroup ↔
      ∀ k, localAbs ((g k : Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ).det) = 1 := by
  have hb : (fun k => Real.log (localAbs ((g k : Matrix (Fin (c.width k)) (Fin (c.width k))
      ℂ).det)) / (2 * c.width k)) = 0 ↔
      ∀ k, localAbs ((g k : Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ).det) = 1 := by
    rw [funext_iff]
    refine forall_congr' fun k => ?_
    have hw : (0 : ℝ) < 2 * c.width k := by
      have := width_pos c k
      positivity
    rw [Pi.zero_apply, div_eq_zero_iff, or_iff_left hw.ne']
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero (localAbs_pos (Matrix.GeneralLinearGroup.det (g k))),
      fun e => by rw [e, Real.log_one]⟩
  rw [mem_zeroLevi_iff_splitCoord_eq_zero, splitCoord_unitaryLeviEquiv, ← hb]
  constructor
  · intro h0
    funext k
    have h1 := congrArg (fun X : (unitaryStandard b c).pair.splitPart =>
      (X : Matrix (Index b n) (Index b n) ℂ) (blockPos b c k ⟨0, width_pos c k⟩)
        (blockPos b c k ⟨0, width_pos c k⟩)) h0
    have h2 : ((unitaryBlockSplit b c (fun k => Real.log (localAbs ((g k : Matrix (Fin (c.width k))
        (Fin (c.width k)) ℂ).det)) / (2 * c.width k)) : (unitaryStandard b c).pair.splitPart) :
          Matrix (Index b n) (Index b n) ℂ) (blockPos b c k ⟨0, width_pos c k⟩)
          (blockPos b c k ⟨0, width_pos c k⟩) =
        algebraMap ℝ ℂ (Real.log (localAbs ((g k : Matrix (Fin (c.width k))
          (Fin (c.width k)) ℂ).det)) / (2 * c.width k)) := by
      rw [coe_unitaryBlockSplit, Matrix.diagonal_apply_eq, cutLabel_blockPos, blockLabel_key]
    rw [h2] at h1
    exact (algebraMap ℝ ℂ).injective (h1.trans (map_zero (algebraMap ℝ ℂ)).symm)
  · intro h1
    rw [h1, map_zero]

/-- The coefficient formula `ξ (unitaryBlockSplit x) = ∑_k x_k ξ(e_k)`. -/
theorem apply_unitaryBlockSplit (ξ : (unitaryStandard b c).pair.ComplexDual) (x : c.ends → ℝ) :
    ξ (unitaryBlockSplit b c x) =
      ∑ k, (x k : ℂ) * ξ (unitaryBlockSplit b c (Pi.single k 1)) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (Pi.single k (x k) : c.ends → ℝ) = x k • Pi.single k 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul, Complex.real_smul]

universe w v

/-- In a Hilbert block model of a representation `π` of the standard unitary Levi subgroup on
which the split part acts by the character `exp ξ`, the positive scalar `exp t` of the block `k`
acts on the block representation `τ k` by `exp (t ξ(e_k))`, where
`e_k = unitaryBlockSplit (δ_k)`. -/
theorem unitary_block_action
    {π : HilbertRepresentation.{_, w} (unitaryStandard b c).pair.leviSubgroup}
    [Nontrivial π.Space]
    {τ : ∀ k : c.ends,
      HilbertRepresentation.{_, v} (Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ)}
    {σ : HilbertRepresentation.{_, v}
      (QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last)))}
    (hm : IsHilbertBlockModel _ _ (unitaryLeviEquiv b c) π τ σ)
    {ξ : (unitaryStandard b c).pair.ComplexDual} (hξ : Component.SplitAction π ξ)
    (k : c.ends) (t : ℝ) (z : (τ k).Space) :
    (τ k).action (posScalar (c.width k) ℂ t) z =
      Complex.exp (t * ξ (unitaryBlockSplit b c (Pi.single k 1))) • z := by
  refine hm.block_action_eq_smul k _ _ (fun v => ?_) z
  have he : ((Pi.mulSingle k (posScalar (c.width k) ℂ t) : c.Blocks ℂ),
      (1 : QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last)))) =
      ((fun k' => posScalar (c.width k') ℂ ((Pi.single k t : c.ends → ℝ) k')), 1) := by
    refine Prod.ext (funext fun k' => ?_) rfl
    change (Pi.mulSingle k (posScalar (c.width k) ℂ t) : c.Blocks ℂ) k' =
      posScalar (c.width k') ℂ ((Pi.single k t : c.ends → ℝ) k')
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
  have h1 : unitaryLeviEquiv b c (Pi.mulSingle k (posScalar (c.width k) ℂ t), 1) =
      (unitaryStandard b c).pair.splitPartExp (unitaryBlockSplit b c (t • Pi.single k 1)) := by
    rw [he, unitaryLeviEquiv_posScalar, hs]
  refine (congrArg (fun y => π.action y v) h1).trans ((hξ _ v).trans ?_)
  rw [map_smul, map_smul, Complex.real_smul]

/-- Reconstruction of a representation of the standard unitary Levi subgroup with split
character `exp ξ` from its restriction to the zero Levi subgroup, in the block coordinates. -/
theorem unitary_action_eq
    {π : HilbertRepresentation.{_, w} (unitaryStandard b c).pair.leviSubgroup}
    {ξ : (unitaryStandard b c).pair.ComplexDual} (hξ : Component.SplitAction π ξ)
    (g : c.Blocks ℂ) (h : QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last)))
    (x : π.Space) :
    π.action (unitaryLeviEquiv b c (g, h)) x =
      Complex.exp (∑ k, ((Real.log (localAbs ((g k : Matrix (Fin (c.width k)) (Fin (c.width k))
          ℂ).det)) / (2 * c.width k) : ℝ) : ℂ) *
          ξ (unitaryBlockSplit b c (Pi.single k 1))) •
        (Component.onZero π).action
          ((unitaryStandard b c).pair.zeroLeviPart (unitaryLeviEquiv b c (g, h))) x := by
  refine (hξ.action _ x).trans (congrArg (fun s : ℂ => Complex.exp s • (Component.onZero π).action
    ((unitaryStandard b c).pair.zeroLeviPart (unitaryLeviEquiv b c (g, h))) x) ?_)
  rw [splitCoord_unitaryLeviEquiv]
  exact apply_unitaryBlockSplit b c ξ _

end UnitaryZero

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
