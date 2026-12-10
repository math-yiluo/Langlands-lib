import Langlands.BaseChange.CyclicIwahoriSimpleCosets
import Langlands.BaseChange.IwahoriSliceTrace
import Langlands.BaseChange.ParabolicConjugateParahoric
import Langlands.BaseChange.StandardIwahoriBlockFactorization
import Langlands.Group.GL.MirabolicOppositeIntersection
import Langlands.Group.GL.TwoBlockUnipotent
import Langlands.AllField.Group.GL.BlockContractionProof
import Langlands.Representation.Jacquet.IwahoriContraction

/-! # Contraction by the rotation of the first block -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet CyclicIwahoriSimpleCosets GeneralLinear ValuativeRel

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) (m : ℕ)

local notation "G" => GeneralLinear (m + 2) F
local notation "B" => BlockShape.binary (m + 1) 1 (Nat.succ_pos m) zero_lt_one
local notation "I" => rotationParahoric hϖ (BlockShape.singletons (m + 2))
local notation "ζ" => iwahoriRotation hϖ (m + 1)
local notation "p" => Fin.castSucc (Fin.last m)
local notation "q" => Fin.last (m + 1)
local notation "s" => permutation (m + 2) F (Equiv.swap p q)
local notation "T" => LocalFieldData.ofInstances F
local notation "M" => BlockShape.leviSubgroup B F
local notation "N" => BlockShape.unipotentSubgroup B F
local notation "Nbar" => BlockShape.oppositeUnipotentSubgroup B F

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem rotation_entry (r : ℕ) (a b : Fin (r + 1)) :
    iwahoriRotation hϖ r a b =
      if b = finRotate (r + 1) a then rotationWeight r ϖ a else 0 := by
  rw [IwahoriSliceTrace.coe_iwahoriRotation_eq, Matrix.diagonal_mul]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some_inj]
  by_cases h : b = finRotate (r + 1) a
  · subst b
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
  · simp only [h, Ne.symm h, ite_false, mul_zero]

private theorem castSucc_ne_last (a : Fin (m + 1)) :
    a.castSucc ≠ q := by
  intro h
  have ha := a.isLt
  have hval := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hval
  omega

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem swap_rotation_castSucc_entry (a : Fin (m + 1)) (b : Fin (m + 2)) :
    (s * ζ) a.castSucc b =
      if b = (finRotate (m + 1) a).castSucc then rotationWeight m ϖ a else 0 := by
  rw [permutation_mul_entry, Equiv.swap_inv, rotation_entry]
  by_cases ha : a = Fin.last m
  · subst a
    rw [Equiv.swap_apply_left, finRotate_last, finRotate_last]
    simp [rotationWeight, Fin.castSucc_zero]
  · have hap : a.castSucc ≠ p := fun h => ha (Fin.castSucc_injective _ h)
    rw [Equiv.swap_apply_of_ne_of_ne hap (castSucc_ne_last m a)]
    have hrot : finRotate (m + 2) a.castSucc = (finRotate (m + 1) a).castSucc := by
      apply Fin.ext
      rw [coe_finRotate_of_ne_last (castSucc_ne_last m a), Fin.val_castSucc,
        Fin.val_castSucc, coe_finRotate_of_ne_last ha]
    rw [hrot]
    simp only [rotationWeight, ite_eq_right (castSucc_ne_last m a), ite_eq_right ha]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem swap_rotation_last_entry (b : Fin (m + 2)) :
    (s * ζ) q b = if b = q then 1 else 0 := by
  rw [permutation_mul_entry, Equiv.swap_inv, Equiv.swap_apply_right, rotation_entry]
  have hp := castSucc_ne_last m (Fin.last m)
  have hrot : finRotate (m + 2) p = q := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last hp, Fin.val_castSucc, Fin.val_last, Fin.val_last]
  simp only [hrot, rotationWeight, ite_eq_right hp]

private def firstBlockRotation : (B).Levi F :=
  Fin.cases (motive := fun i : Fin 2 => GeneralLinear ((B).size i) F)
    (iwahoriRotation hϖ m) (fun _ => 1)

private theorem index_lastBlock (a : Fin 1) : (B).index (1 : Fin 2) a = q := by
  rw [BlockShape.binary_index_one]
  apply Fin.ext
  have ha := a.isLt
  simp only [Fin.val_natAdd, Fin.val_last]
  omega

set_option maxHeartbeats 800000 in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem swap_rotation_eq_leviEmbedding :
    s * ζ = (B).leviEmbedding F (firstBlockRotation hϖ m) := by
  apply Units.ext
  apply (B).matrix_ext_index
  intro i j a b
  fin_cases i <;> fin_cases j
  · change Fin (m + 1) at a b
    change (s * ζ) ((B).index (0 : Fin 2) a) ((B).index (0 : Fin 2) b) =
      (B).leviEmbedding F (firstBlockRotation hϖ m)
        ((B).index (0 : Fin 2) a) ((B).index (0 : Fin 2) b)
    refine Eq.trans ?_ ((B).leviEmbedding_apply_same F (firstBlockRotation hϖ m)
      (0 : Fin 2) a b).symm
    rw [BlockShape.binary_index_zero (m + 1) 1 _ _ a,
      BlockShape.binary_index_zero (m + 1) 1 _ _ b]
    change (s * ζ) a.castSucc b.castSucc = iwahoriRotation hϖ m a b
    rw [swap_rotation_castSucc_entry, rotation_entry]
    simp only [Fin.castSucc_inj]
  · change Fin (m + 1) at a
    change Fin 1 at b
    change (s * ζ) ((B).index (0 : Fin 2) a) ((B).index (1 : Fin 2) b) =
      (B).leviEmbedding F (firstBlockRotation hϖ m)
        ((B).index (0 : Fin 2) a) ((B).index (1 : Fin 2) b)
    refine Eq.trans ?_ ((B).leviEmbedding_apply_ne F (firstBlockRotation hϖ m)
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) a b (by decide : (0 : Fin 2) ≠ 1)).symm
    rw [BlockShape.binary_index_zero (m + 1) 1 _ _ a, index_lastBlock m b]
    change (s * ζ) a.castSucc q = 0
    rw [swap_rotation_castSucc_entry, ite_eq_right (castSucc_ne_last m _).symm]
  · change Fin 1 at a
    change Fin (m + 1) at b
    change (s * ζ) ((B).index (1 : Fin 2) a) ((B).index (0 : Fin 2) b) =
      (B).leviEmbedding F (firstBlockRotation hϖ m)
        ((B).index (1 : Fin 2) a) ((B).index (0 : Fin 2) b)
    refine Eq.trans ?_ ((B).leviEmbedding_apply_ne F (firstBlockRotation hϖ m)
      (i := (1 : Fin 2)) (j := (0 : Fin 2)) a b (by decide : (1 : Fin 2) ≠ 0)).symm
    rw [index_lastBlock m a, BlockShape.binary_index_zero (m + 1) 1 _ _ b]
    change (s * ζ) q b.castSucc = 0
    rw [swap_rotation_last_entry, ite_eq_right (castSucc_ne_last m _)]
  · change Fin 1 at a b
    change (s * ζ) ((B).index (1 : Fin 2) a) ((B).index (1 : Fin 2) b) =
      (B).leviEmbedding F (firstBlockRotation hϖ m)
        ((B).index (1 : Fin 2) a) ((B).index (1 : Fin 2) b)
    refine Eq.trans ?_ ((B).leviEmbedding_apply_same F (firstBlockRotation hϖ m)
      (1 : Fin 2) a b).symm
    rw [index_lastBlock m a, index_lastBlock m b, swap_rotation_last_entry, ite_eq_left rfl]
    change (1 : F) = (1 : GeneralLinear 1 F) a b
    rw [Subsingleton.elim a b]
    simp

private def rotationScalar : Fin (B).length → Fˣ :=
  Fin.cases (Units.mk0 (ϖ : F) (uniformizer_ne_zero' hϖ)) (fun _ => 1)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem swap_rotation_pow :
    (s * ζ) ^ (m + 1) = (B).blockScalar F (rotationScalar hϖ m) := by
  rw [swap_rotation_eq_leviEmbedding, ← map_pow]
  apply congrArg ((B).leviEmbedding F)
  funext i
  change firstBlockRotation hϖ m i ^ (m + 1) = GeneralLinear.scalar (rotationScalar hϖ m i)
  fin_cases i
  · exact ParabolicConjugateParahoric.iwahoriRotation_pow_card_eq_scalar hϖ m
  · change (1 : GeneralLinear 1 F) ^ (m + 1) = GeneralLinear.scalar (1 : Fˣ)
    rw [one_pow, map_one]

private theorem rotationScalar_strict :
    AllField.GeneralLinear.BlockShape.IsStrictlyContracting B T (rotationScalar hϖ m) := by
  have hϖabs : (T).normalizedAbs (ϖ : F) < 1 := by
    rw [← (T).normalizedAbs_one]
    apply lt_of_not_ge
    intro h
    have hv := ((T).normalizedAbs_le_iff_of_ne_zero one_ne_zero (uniformizer_ne_zero' hϖ)).mp h
    let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
    have hv' : valuation F 1 ≤ valuation F (ϖ : F) :=
      (map_le_map_iff e).mp hv
    rw [map_one] at hv'
    exact (not_le_of_gt (val_uniformizer_lt_one hϖ)) hv'
  intro i j hij
  change i.val < j.val at hij
  have hi : i = (0 : Fin 2) := Fin.ext (by
    change i.val = 0
    have hj := j.isLt
    change j.val < 2 at hj
    omega)
  have hj : j = (1 : Fin 2) := Fin.ext (by
    change j.val = 1
    have hj := j.isLt
    change j.val < 2 at hj
    omega)
  subst i
  subst j
  change (T).normalizedAbs (((Units.mk0 (ϖ : F) (uniformizer_ne_zero' hϖ)) * 1⁻¹ : Fˣ) : F) < 1
  simpa only [inv_one, mul_one, Units.val_mk0] using hϖabs

private theorem inv_swap_conj_mem_iwahori {x : G} (hx : x ∈ I) (hentry : x p q = 0) :
    s⁻¹ * x * s ∈ I := by
  have hred : red F (m + 1) (toIntegral hϖ ⟨x, hx⟩) p q = 0 := by
    rw [red_apply_resF]
    change resF (x p q) = 0
    rw [hentry, resF_zero]
  exact (mem_conjIntersection_simple_iff hϖ (i := p) (j := q) rfl ⟨x, hx⟩).mpr hred

private theorem inv_swap_rotation_conj_mem_iwahori {x : G}
    (hx : x ∈ I) (hentry : x p q = 0) :
    (s * ζ)⁻¹ * x * (s * ζ) ∈ I := by
  have hs := inv_swap_conj_mem_iwahori hϖ m hx hentry
  have hζ := IwahoriSliceTrace.iwahoriRotation_mem_normalizer (m := m + 1) hϖ
  have hζinv := (Subgroup.normalizer ((I).toSubgroup : Set G)).inv_mem hζ
  have h := (Subgroup.mem_normalizer_iff.mp hζinv _).mp hs
  change ζ⁻¹ * (s⁻¹ * x * s) * (ζ⁻¹)⁻¹ ∈ I at h
  simpa only [inv_inv, mul_inv_rev, mul_assoc] using h

private theorem index_firstBlockLast :
    (B).index (0 : Fin 2) (Fin.last m) = p :=
  BlockShape.binary_index_zero (m + 1) 1 _ _ (Fin.last m)

/-- In the standard Iwahori of `GL_(m+2)`, the product of the last adjacent transposition and
the ambient rotation contracts the unipotent radical for the block shape `(m+1, 1)`. -/
def StandardIwahoriMirabolicContractionStatement : Prop :=
  Jacquet.IsIwahoriContraction I N M Nbar (s * ζ)

set_option maxHeartbeats 800000 in
theorem standardIwahoriMirabolicContraction :
    StandardIwahoriMirabolicContractionStatement hϖ m := by
  let g : G := s * ζ
  let K : OpenSubgroup G := I
  have hM : g ∈ M := ⟨firstBlockRotation hϖ m, (swap_rotation_eq_leviEmbedding hϖ m).symm⟩
  have hNorm := (B).leviSubgroup_le_normalizer_unipotentSubgroup F hM
  have hNormBar := (B).leviSubgroup_le_normalizer_oppositeUnipotentSubgroup F ((M).inv_mem hM)
  have hsInv : s⁻¹ = s := by rw [permutation_inv, Equiv.swap_inv]
  have hζ := IwahoriSliceTrace.iwahoriRotation_mem_normalizer (m := m + 1) hϖ
  let a := rotationScalar hϖ m
  have ha := rotationScalar_strict hϖ m
  have hPow (r : ℕ) : g ^ ((m + 1) * r) = ((B).blockScalar F a) ^ r := by
    rw [pow_mul]
    exact congrArg (· ^ r) (swap_rotation_pow hϖ m)
  change Jacquet.IsIwahoriContraction K N M Nbar g
  refine ⟨hM, standardIwahoriBlockFactorization F B, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hgx : g * x * g⁻¹ ∈ N := (Subgroup.mem_normalizer_iff.mp hNorm x).mp hx.2
    refine ⟨?_, hgx⟩
    change g * x * g⁻¹ ∈ I
    let y := ζ * x * ζ⁻¹
    have hy : y ∈ I := (Subgroup.mem_normalizer_iff.mp hζ x).mp hx.1
    have he : s * y * s⁻¹ = g * x * g⁻¹ := by dsimp [y, g]; group
    have hz₀ : (g * x * g⁻¹) q p = 0 := by
      have hpar := ((B).mem_unipotentSubgroup_iff F _).mp hgx
      simpa only [index_lastBlock, index_firstBlockLast] using
        ((B).mem_parabolic_iff F _).mp hpar.1
          (1 : Fin 2) (0 : Fin 2) (0 : Fin 1) (Fin.last m) (by decide : (0 : Fin 2) < 1)
    rw [← he, permutation_conjugate_entry, Equiv.swap_inv,
      Equiv.swap_apply_right, Equiv.swap_apply_left] at hz₀
    have hy' := inv_swap_conj_mem_iwahori hϖ m hy hz₀
    rw [← he, hsInv]
    simpa only [hsInv] using hy'
  · intro x hx
    refine ⟨inv_swap_rotation_conj_mem_iwahori hϖ m hx.1 ?_,
      (M).mul_mem ((M).mul_mem ((M).inv_mem hM) hx.2) hM⟩
    obtain ⟨l, rfl⟩ := hx.2
    simpa only [index_firstBlockLast, index_lastBlock] using
      (B).leviEmbedding_apply_ne F l (i := (0 : Fin 2)) (j := (1 : Fin 2))
        (Fin.last m) (0 : Fin 1) (by decide : (0 : Fin 2) ≠ 1)
  · intro x hx
    refine ⟨inv_swap_rotation_conj_mem_iwahori hϖ m hx.1 ?_, ?_⟩
    · have hpar := ((B).mem_oppositeUnipotentSubgroup_iff F x).mp hx.2
      simpa only [index_firstBlockLast, index_lastBlock] using
        ((B).mem_oppositeParabolic_iff F x).mp hpar.1
          (0 : Fin 2) (1 : Fin 2) (Fin.last m) (0 : Fin 1) (by decide : (0 : Fin 2) < 1)
    · change g⁻¹ * x * g ∈ Nbar
      simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp hNormBar x).mp hx.2
  · intro x hx
    obtain ⟨r, hr⟩ :=
      AllField.GeneralLinear.BlockShape.strictPowers_eventually_mem_iwahori B T K a ha
        x 1 hx (Nbar).one_mem
    refine ⟨(m + 1) * r, ?_⟩
    rw [hPow]
    exact (hr r le_rfl).1.1
  · intro L
    let C : Set G := (I : Set G) ∩ (Nbar : Set G)
    have hC : IsCompact C :=
      (isCompact_rotationParahoric hϖ _).inter_right ((B).isClosed_oppositeUnipotentSubgroup F)
    obtain ⟨ε, hε, _, hc⟩ :=
      AllField.GeneralLinear.BlockShape.uniformCompactBlockContraction B T ∅ C
        isCompact_empty (Set.empty_subset _) hC Set.inter_subset_right L L.mem_nhds_one
    obtain ⟨r, hr⟩ :=
      AllField.GeneralLinear.BlockShape.strictPowersEventuallyDeep B T a ha ε hε
    refine ⟨(m + 1) * r, fun x hx => ?_⟩
    rw [hPow, ← map_pow ((B).blockScalar F)]
    exact (hc (fun i => a i ^ r) (hr r le_rfl)).2 x hx

end Langlands.BaseChange
