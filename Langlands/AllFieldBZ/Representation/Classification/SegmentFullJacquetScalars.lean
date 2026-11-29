import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts
import Langlands.AllFieldBZ.Representation.Derivative.OrderedCuspidalProductTwistOne
import Langlands.Representation.Classification.SegmentFullJacquetEdges

/-! Equal-block permutations and the separating scalar for segment tensors. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.AllFieldBZ.Classification.SegmentFullJacquet

open Langlands.GeneralLinear Langlands.Geometric Langlands.CuspidalSupport
open Langlands.SegmentFullJacquet (perm_eq_of_weightedSum_eq transport_blockTensor_blockScalarLevi)
open scoped NNReal

universe uF uV

variable (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)

section Scalars

variable {F}

private theorem coe_determinantPowerCharacter_scalar (k : ℕ) (s : ℝ) (a : F.Carrierˣ) :
    (T.determinantPowerCharacter k s (GeneralLinear.scalar a) : ℂ) =
      (((T.normalizedAbsUnits a : ℝ≥0) : ℝ) ^ ((k : ℝ) * s) : ℝ) := by
  rw [coe_realPowerCharacter, T.determinantNorm_scalar, Units.val_pow_eq_pow_val,
    NNReal.coe_pow, ← Real.rpow_natCast, ← Real.rpow_mul (T.normalizedAbsUnits a : ℝ≥0).coe_nonneg]

/-- The entries `ϖ^(m^j)` of the separating block scalar. -/
def separatingEntries (m : ℕ) : Fin m → F.Carrierˣ :=
  fun j => Langlands.LocalFactor.LocalAbelian.uniformizerUnit T ^ (m ^ (j : ℕ))

/-- The normalized absolute value `q⁻¹` of the uniformizer, as a real number. -/
def uniformizerAbs : ℝ :=
  ((T.normalizedAbsUnits (Langlands.LocalFactor.LocalAbelian.uniformizerUnit T) : ℝ≥0) : ℝ)

theorem uniformizerAbs_pos : 0 < uniformizerAbs T :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
    (T.normalizedAbsUnits (Langlands.LocalFactor.LocalAbelian.uniformizerUnit T)).ne_zero)

theorem uniformizerAbs_lt_one : uniformizerAbs T < 1 := by
  change T.normalizedAbs T.uniformizer < 1
  rw [T.normalizedAbs_uniformizer, zpow_neg_one]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast T.residueCardinality_gt_one)

/-- The scalar by which the separating block scalar acts on a transported
tensor of the segment factors, as a function of the block map `g`. Block `i`
carries `ν^i A`, whose scalar character is `ω ⊗ ν^i`. -/
def segmentScalar (ω : F.Carrierˣ →* ℂˣ) (r m : ℕ) (g : Fin m → Fin m) : ℂ :=
  ∏ i : Fin m, (((ω * (T.determinantPowerCharacter r ((i : ℕ) : ℝ)).comp
    GeneralLinear.scalar) (separatingEntries T m (g i)) : ℂˣ) : ℂ)

theorem segmentScalar_eq (ω : F.Carrierˣ →* ℂˣ) (r m : ℕ) (g : Equiv.Perm (Fin m)) :
    segmentScalar T ω r m g = (∏ j, (ω (separatingEntries T m j) : ℂ)) *
      ((uniformizerAbs T ^ (r * ∑ i : Fin m, (i : ℕ) * m ^ (g i : ℕ)) : ℝ) : ℂ) := by
  unfold segmentScalar
  simp only [MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply,
    coe_determinantPowerCharacter_scalar T]
  rw [Finset.prod_mul_distrib, Equiv.prod_comp g (fun j => (ω (separatingEntries T m j) : ℂ))]
  congr 1
  have hterm : ∀ i : Fin m,
      ((T.normalizedAbsUnits (separatingEntries T m (g i)) : ℝ≥0) : ℝ) ^
          ((r : ℝ) * ((i : ℕ) : ℝ)) =
        uniformizerAbs T ^ (m ^ (g i : ℕ) * (r * (i : ℕ))) := by
    intro i
    have h1 : ((T.normalizedAbsUnits (separatingEntries T m (g i)) : ℝ≥0) : ℝ) =
        uniformizerAbs T ^ (m ^ (g i : ℕ)) := by
      simp [separatingEntries, uniformizerAbs, map_pow, Units.val_pow_eq_pow_val]
    rw [h1, show (r : ℝ) * ((i : ℕ) : ℝ) = ((r * (i : ℕ) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← pow_mul]
  simp only [hterm]
  have hsum : ∑ i : Fin m, m ^ (g i : ℕ) * (r * (i : ℕ)) =
      r * ∑ i : Fin m, (i : ℕ) * m ^ (g i : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← Complex.ofReal_prod, Finset.prod_pow_eq_pow_sum, hsum]

/-- The segment scalars of distinct block permutations are distinct. -/
theorem segmentScalar_injective (ω : F.Carrierˣ →* ℂˣ) {r : ℕ} (hr : 0 < r) (m : ℕ)
    {g g' : Equiv.Perm (Fin m)}
    (h : segmentScalar T ω r m g = segmentScalar T ω r m g') : g = g' := by
  rw [segmentScalar_eq, segmentScalar_eq] at h
  have hK : (∏ j, (ω (separatingEntries T m j) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Units.ne_zero _
  have h' := mul_left_cancel₀ hK h
  have h'' := Complex.ofReal_injective h'
  have hpow := (pow_right_strictAnti₀ (uniformizerAbs_pos T) (uniformizerAbs_lt_one T)).injective h''
  exact perm_eq_of_weightedSum_eq (Nat.eq_of_mul_eq_mul_left hr hpow)

end Scalars

/-- The block map of a minimal self-conjugating permutation of the uniform shape,
as a permutation of the blocks. -/
def blockPerm {m r : ℕ} {hr : 0 < r}
    (w : MinimalConjugatingPermutations (F := F.Carrier) (BlockShape.uniform m r hr)
      (BlockShape.uniform m r hr)) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (α := Fin m) (β := Fin m)
    (blockMap (BlockShape.uniform m r hr) (BlockShape.uniform m r hr) w.val.val)
    (TotalConjugatingCount.blockMap_bijective w.property)

theorem blockPerm_apply {m r : ℕ} {hr : 0 < r}
    (w : MinimalConjugatingPermutations (F := F.Carrier) (BlockShape.uniform m r hr)
      (BlockShape.uniform m r hr)) (i : Fin m) :
    blockPerm F w i =
      blockMap (BlockShape.uniform m r hr) (BlockShape.uniform m r hr) w.val.val i := rfl

theorem blockPerm_injective {m r : ℕ} {hr : 0 < r} :
    Function.Injective (blockPerm F (m := m) (r := r) (hr := hr)) := by
  intro w w' h
  have hx := TotalConjugatingCount.eq_of_blockValue_eq (F := F.Carrier)
    (BlockShape.uniform m r hr) ⟨_, w⟩ ⟨_, w'⟩ (fun i => by
      change (blockPerm F w i : ℕ) = (blockPerm F w' i : ℕ)
      rw [h])
  exact eq_of_heq (Sigma.mk.inj_iff.mp hx).2

/-- Every permutation of the blocks of the uniform shape is the block map of a
minimal self-conjugating permutation, the canonical block reordering. -/
theorem blockPerm_surjective {m r : ℕ} {hr : 0 < r} :
    Function.Surjective (blockPerm F (m := m) (r := r) (hr := hr)) := by
  intro g
  have hperm : (BlockShape.uniform m r hr).permute g.symm = BlockShape.uniform m r hr :=
    BlockShape.ext_of_size rfl fun _ => rfl
  have hmin := isMinimalRepresentative_blockPermutation (BlockShape.uniform m r hr) g.symm
  have hconj := conjugatesLevi_blockPermutation (F := F.Carrier) (BlockShape.uniform m r hr) g.symm
  have hidx := blockIndex_blockPermutation (BlockShape.uniform m r hr) g.symm
  have hval : ∀ x, (blockIndex ((BlockShape.uniform m r hr).permute g.symm) x : ℕ) =
      (blockIndex (BlockShape.uniform m r hr) x : ℕ) := fun x => by rw [hperm]
  rw [hperm] at hmin hconj
  refine ⟨⟨⟨(BlockShape.uniform m r hr).blockPermutation g.symm, hmin⟩, hconj⟩, ?_⟩
  ext i
  change (blockIndex (BlockShape.uniform m r hr)
    ((BlockShape.uniform m r hr).blockPermutation g.symm
      ((BlockShape.uniform m r hr).index i ⟨0, hr⟩)) : ℕ) = g i
  rw [← hval, congrArg Fin.val (hidx _)]
  have hb := blockIndex_index (BlockShape.uniform m r hr) i ⟨0, hr⟩
  exact congrArg (fun j => ((g.symm.symm j : Fin m) : ℕ)) hb

/-- A minimal self-conjugating permutation of the uniform shape is also minimal for
the shape merging blocks `k` and `k + 1` exactly when it keeps their order. -/
theorem isMinimalRepresentative_adjacentMerge_iff {m r : ℕ} {hr : 0 < r} (k : ℕ)
    (hk : k + 1 < (BlockShape.uniform m r hr).length)
    (w : MinimalConjugatingPermutations (F := F.Carrier) (BlockShape.uniform m r hr)
      (BlockShape.uniform m r hr)) :
    IsMinimalRepresentative ((BlockShape.uniform m r hr).adjacentMerge k hk)
        (BlockShape.uniform m r hr) w.val.val ↔
      blockPerm F w ⟨k, by simp at hk; omega⟩ < blockPerm F w ⟨k + 1, hk⟩ := by
  have hw := w.property
  have hmin := w.val.property
  rw [isMinimalRepresentative_iff] at hmin ⊢
  have hbi : ∀ a, blockIndex (BlockShape.uniform m r hr) (w.val.val a) =
      blockPerm F w (blockIndex (BlockShape.uniform m r hr) a) :=
    fun a => TotalConjugatingCount.blockIndex_apply hw a
  have hlt : ∀ x y : Fin (m * r), blockIndex (BlockShape.uniform m r hr) x <
      blockIndex (BlockShape.uniform m r hr) y → x < y := fun x y h =>
    lt_of_not_ge fun hyx => absurd (Geometric.blockIndex_monotone _ hyx) (not_le.mpr h)
  have hk0 : k < m := by simp at hk; omega
  have hk1 : k + 1 < m := by simpa using hk
  constructor
  · rintro ⟨h1, -⟩
    have hab := h1 ((BlockShape.uniform m r hr).index ⟨k, hk0⟩ ⟨0, hr⟩)
      ((BlockShape.uniform m r hr).index ⟨k + 1, hk1⟩ ⟨0, hr⟩)
      (by
        rw [BlockShape.blockIndex_adjacentMerge, BlockShape.blockIndex_adjacentMerge,
          blockIndex_index, blockIndex_index, BlockShape.adjacentCollapse_eq_iff]
        right; left
        exact ⟨rfl, rfl⟩)
      (hlt _ _ (by
        rw [blockIndex_index, blockIndex_index]
        exact Fin.lt_def.mpr (by simp)))
    have hle := Geometric.blockIndex_monotone (BlockShape.uniform m r hr) hab.le
    rw [hbi, hbi, blockIndex_index, blockIndex_index] at hle
    refine lt_of_le_of_ne hle fun heq => ?_
    have := congrArg Fin.val ((blockPerm F w).injective heq)
    simp at this
  · intro hg
    refine ⟨fun a b hab hab' => ?_, hmin.2⟩
    rw [BlockShape.blockIndex_adjacentMerge, BlockShape.blockIndex_adjacentMerge,
      BlockShape.adjacentCollapse_eq_iff] at hab
    rcases hab with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hmin.1 a b h hab'
    · apply hlt
      rw [hbi, hbi]
      have ha' : blockIndex (BlockShape.uniform m r hr) a = ⟨k, hk0⟩ := Fin.ext ha
      have hb' : blockIndex (BlockShape.uniform m r hr) b = ⟨k + 1, hk1⟩ := Fin.ext hb
      rw [ha', hb']
      exact hg
    · exfalso
      have := Geometric.blockIndex_monotone (BlockShape.uniform m r hr) hab'.le
      rw [Fin.le_def, ha, hb] at this
      omega

/-- The separating block scalar `diag(ϖ^(m^0) I_r, …, ϖ^(m^(m-1)) I_r)`. -/
def separatingScalar (m r : ℕ) (hr : 0 < r) : (BlockShape.uniform m r hr).Levi F.Carrier :=
  (BlockShape.uniform m r hr).blockScalarLevi F.Carrier (separatingEntries T m)

theorem separatingScalar_comm (m r : ℕ) (hr : 0 < r)
    (g : (BlockShape.uniform m r hr).Levi F.Carrier) :
    separatingScalar F T m r hr * g = g * separatingScalar F T m r hr := by
  funext i
  exact (Subgroup.mem_center_iff.mp (scalarToCenter (separatingEntries T m i)).property
    (g i)).symm

/-- Minimal self-conjugating permutations of the uniform shape correspond to
permutations of its blocks. -/
def blockPermEquiv (m r : ℕ) (hr : 0 < r) :
    MinimalConjugatingPermutations (F := F.Carrier) (BlockShape.uniform m r hr)
      (BlockShape.uniform m r hr) ≃ Equiv.Perm (Fin m) :=
  Equiv.ofBijective (blockPerm F) ⟨blockPerm_injective F, blockPerm_surjective F⟩

@[simp]
theorem blockPermEquiv_apply (m r : ℕ) (hr : 0 < r)
    (w : MinimalConjugatingPermutations (F := F.Carrier) (BlockShape.uniform m r hr)
      (BlockShape.uniform m r hr)) :
    blockPermEquiv F m r hr w = blockPerm F w := rfl

@[simp]
theorem blockPerm_blockPermEquiv_symm (m r : ℕ) (hr : 0 < r) (g : Equiv.Perm (Fin m)) :
    blockPerm F ((blockPermEquiv F m r hr).symm g) = g :=
  (blockPermEquiv F m r hr).apply_symm_apply g

/-- Weyl transport of a uniform block tensor reorders its factors by the
inverse block permutation. -/
theorem nonempty_transport_equiv_permuted {m r : ℕ} (hr : 0 < r)
    (A : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length, SmoothRep.{0,uF,uV} ℂ
        (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier))
    (w : MinimalConjugatingPermutations (F := F.Carrier) (BlockShape.uniform m r hr)
      (BlockShape.uniform m r hr)) :
    letI := T.topology
    Nonempty ((transport _ _ w.val.val w.property
        (FiniteTensor.externalSmoothObject A).representation).Equiv
      (FiniteTensor.externalSmoothObject
        (fun i => A ((blockPerm F w).symm i))).representation) := by
  let := T.topology
  have hidx : ∀ a, (blockIndex (BlockShape.uniform m r hr) (w.val.val a) : ℕ) =
      ((blockPerm F w).symm.symm (blockIndex (BlockShape.uniform m r hr) a) : ℕ) := by
    intro a
    rw [Equiv.symm_symm, TotalConjugatingCount.blockIndex_apply w.property a]
    rfl
  obtain ⟨-, hw⟩ := eq_blockPermutation_of_blockIndex (F := F.Carrier)
    (BlockShape.uniform m r hr) (blockPerm F w).symm w.val.val w.property w.val.property hidx
  have hconj := conjugatesLevi_blockPermutation (F := F.Carrier)
    (BlockShape.uniform m r hr) (blockPerm F w).symm
  have hcongr : ∀ (w' : Equiv.Perm (Fin (m * r)))
      (h1 : ConjugatesLevi (F := F.Carrier) (BlockShape.uniform m r hr)
        (BlockShape.uniform m r hr) w')
      (h2 : ConjugatesLevi (F := F.Carrier) (BlockShape.uniform m r hr)
        (BlockShape.uniform m r hr)
        ((BlockShape.uniform m r hr).blockPermutation (blockPerm F w).symm)),
      w' = (BlockShape.uniform m r hr).blockPermutation (blockPerm F w).symm →
      transport _ _ w' h1
          (FiniteTensor.externalSmoothObject A).representation =
        transport _ _ _ h2
          (FiniteTensor.externalSmoothObject A).representation := by
    rintro w' h1 h2 rfl
    rfl
  rw [hcongr w.val.val w.property hconj hw]
  exact ⟨blockPermutationTensorEquiv (F := F.Carrier) (BlockShape.uniform m r hr)
    (blockPerm F w).symm hconj (fun i => (A i).representation)⟩

end Langlands.AllFieldBZ.Classification.SegmentFullJacquet
