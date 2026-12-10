import Langlands.Representation.Jacquet.IwahoriPermutationCompression
import Langlands.BaseChange.ParahoricBlockReduction
import Langlands.BushnellKutzko.SplitTypeJacquet.CoarseContraction
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction

/-!
# A contracting diagonal with injective Iwahori compression

Diagonal steps across the coordinate cuts are inverse rotations times
permutation matrices. The two-block Iwahori factorization allows successive
steps to be compressed multiplicatively when the previous diagonal is ordered.
-/

noncomputable section

open ValuativeRel Langlands.GeneralLinear Langlands.BaseChange
open Langlands.BushnellKutzko.SplitTypeJacquet
open scoped Classical

namespace Langlands.Jacquet

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

local notation "G" => GL (Fin (m + 1)) F
local notation "B₀" => BlockShape.singletons (m + 1)
local notation "blk" => blkOf B₀
local notation "I" => rotationParahoric hπ B₀
local notation "hI" => isCompact_rotationParahoric hπ B₀
local notation "P" => GeneralLinear.permutation (m + 1) F

omit [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem singleton_blk (i : Fin (m + 1)) : blk i = i.val := by
  have h := Geometric.blockIndex_index B₀ i (0 : Fin 1)
  have hi : (B₀).index i (0 : Fin 1) = i := BlockShape.singletons_index i (0 : Fin 1)
  rw [hi] at h
  exact congrArg Fin.val h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coarseNbar_apply_eq_zero {b : ℕ} {g : G}
    (hg : g ∈ coarseNbar F blk b) {i j : Fin (m + 1)} (hji : j < i) : g i j = 0 := by
  obtain ⟨X, hX⟩ := hg
  have he : g = (coarseReindex F blk b).symm (lowerHom X) :=
    ((coarseReindex F blk b).symm_apply_eq.mpr hX).symm
  change g.val i j = 0
  rw [he, coe_coarseReindex_symm_apply]
  change ((lowerHom (Multiplicative.ofAdd X.toAdd)).val :
      Matrix (Late blk b ⊕ Early blk b) (Late blk b ⊕ Early blk b) F)
    ((coarseEquiv blk b).symm i) ((coarseEquiv blk b).symm j) = 0
  rw [coe_lowerHom, coarse_entry (Matrix.fromBlocks 1 0 X.toAdd 1) i j]
  by_cases hi : b ≤ blk i <;> by_cases hj : b ≤ blk j
  · simp only [dite_eq_left hi, dite_eq_left hj, Matrix.fromBlocks_apply₁₁]
    exact Matrix.one_apply_ne (fun h => hji.ne' (congrArg (fun k : Late blk b => k.val) h))
  · simp [hi, hj]
  · simp only [singleton_blk] at hi hj
    change j.val < i.val at hji
    omega
  · simp only [dite_eq_right hi, dite_eq_right hj, Matrix.fromBlocks_apply₂₂]
    exact Matrix.one_apply_ne (fun h => hji.ne' (congrArg (fun k : Early blk b => k.val) h))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem inOrd_diagonal_conj_upper (d : Fin (m + 1) → Fˣ)
    (hd : Monotone fun i => valuation F (d i : F)) (g : G) (hg : InOrd blk g.val)
    (hu : ∀ i j : Fin (m + 1), j < i → g i j = 0) :
    InOrd blk (Iwasawa.diagonalUnits d * g * (Iwasawa.diagonalUnits d)⁻¹).val := by
  intro i j
  rw [diagonalUnits_conj_apply]
  by_cases h : j < i
  · simp [hu i j h, zero_lt_one]
  · refine ⟨?_, fun hij => (h ?_).elim⟩
    · rw [mul_right_comm, map_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀,
        ← div_eq_mul_inv]
      exact mul_le_one' ((div_le_one₀ (Iwasawa.valuation_pos (valuation F) (d j))).mpr
        (hd (le_of_not_gt h))) (hg i j).1
    · change j.val < i.val
      simpa only [singleton_blk] using hij

private theorem iwahori_factor_for_cut (d : Fin (m + 1) → Fˣ)
    (hd : Monotone fun i => valuation F (d i : F)) (b : ℕ) (g : G) (hg : g ∈ I) :
    ∃ l r : G, g = l * r ∧
      Iwasawa.diagonalUnits d * l * (Iwasawa.diagonalUnits d)⁻¹ ∈ I ∧
      aElt blk b hπ * r * (aElt blk b hπ)⁻¹ ∈ I := by
  have hg' : g ∈ J0 F blk := hg
  obtain ⟨l, hl, t, ht, u, hu, h⟩ := coarse_factor (j := b) hg'
  refine ⟨l, t * u, h.trans (mul_assoc _ _ _), ?_, ?_⟩
  · change Iwasawa.diagonalUnits d * l * (Iwasawa.diagonalUnits d)⁻¹ ∈ J0 F blk
    refine ⟨inOrd_diagonal_conj_upper d hd l hl.1.1.1 (fun _ _ => coarseNbar_apply_eq_zero hl.2), ?_⟩
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    exact inOrd_diagonal_conj_upper d hd l⁻¹ hl.1.1.2
      (fun _ _ => coarseNbar_apply_eq_zero (inv_mem hl.2))
  · let a := aElt blk b hπ
    change a * (t * u) * a⁻¹ ∈ J0 F blk
    have ht₀ := aElt_inv_conj_levi hπ ht.2
    have hre : a * (t * u) * a⁻¹ = t * (a * u * a⁻¹) := by
      calc a * (t * u) * a⁻¹ = a * ((a⁻¹ * t * a) * u) * a⁻¹ := by rw [ht₀]
        _ = _ := by group
    rw [hre]
    refine mul_mem ht.1 ?_
    obtain ⟨Y, hY⟩ := hu.2
    have hu' : u = (coarseReindex F blk b).symm (upperHom (.ofAdd Y.toAdd)) :=
      ((coarseReindex F blk b).symm_apply_eq.mpr hY).symm
    rw [hu', aElt_conj_upper hπ]
    apply J1_le_J0
    apply coarse_upper_mem_J1
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    apply val_uniformizer_mul_lt_one hπ
    have heY : Y.toAdd i j = u.val i.val j.val := upper_entry (Y := Y.toAdd) hY i j
    rw [heY]
    exact (hu.1.1.1 i.val j.val).1

private def inverseUniformizer : Fˣ :=
  (Units.mk0 (π : F) (uniformizer_ne_zero' hπ))⁻¹

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem one_lt_valuation_inverseUniformizer :
    1 < valuation F (inverseUniformizer hπ : F) := by
  simp only [inverseUniformizer, Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀]
  exact (one_lt_inv₀ (Iwasawa.valuation_pos (valuation F)
    (Units.mk0 (π : F) (uniformizer_ne_zero' hπ)))).mpr (val_uniformizer_lt_one hπ)

private def cutUnits (b : ℕ) (i : Fin (m + 1)) : Fˣ :=
  if b ≤ i.val then inverseUniformizer hπ else 1

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diagonalUnits_cutUnits (b : ℕ) :
    Iwasawa.diagonalUnits (cutUnits hπ (m := m) b) = (aElt blk b hπ)⁻¹ := by
  apply Units.ext
  rw [Iwasawa.diagonalUnits_val]
  change Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext i
  simp only [cutUnits, coarseScale, singleton_blk]
  split_ifs <;> simp [inverseUniformizer]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem rotation_pow_eq_cut_mul_permutation (b : ℕ) (hb : b ≤ m + 1) :
    ∃ w : Equiv.Perm (Fin (m + 1)),
      iwahoriRotation hπ m ^ (m + 1 - b) = aElt blk b hπ * P w := by
  let r := m + 1 - b
  have hr : r ≤ m + 1 := Nat.sub_le _ _
  let e : Equiv.Perm (Fin (m + 1)) :=
    Equiv.ofBijective (shiftCoord hr) ⟨shiftCoord_injective hr, shiftCoord_surjective hr⟩
  refine ⟨e.symm, ?_⟩
  apply Units.ext
  ext i j
  have he : e i = shiftCoord hr i := rfl
  have heq : i = e.symm j ↔ shiftCoord hr i = j := by
    rw [← he]
    exact e.eq_symm_apply
  have hvalue : (π : F) ^ shiftExponent r i = coarseScale π blk b i := by
    have hcut : i.val + r < m + 1 ↔ ¬ b ≤ i.val := by
      dsimp [r]
      omega
    rw [shiftExponent, coarseScale, singleton_blk]
    by_cases h : b ≤ i.val
    · have h' : ¬ i.val + r < m + 1 := fun hi => hcut.mp hi h
      simp [h, h']
    · simp [h, hcut.mpr h]
  have hentry : (iwahoriRotation hπ m ^ r : G) i j =
      (π : F) ^ shiftExponent r i * Pi.single (M := fun _ => F) j 1 (shiftCoord hr i) := by
    calc (iwahoriRotation hπ m ^ r : G) i j =
        Matrix.mulVec (iwahoriRotation hπ m ^ r : G).val (Pi.single j 1) i := by
          rw [Matrix.mulVec_single_one]
          rfl
      _ = _ := by
        rw [← Matrix.mulVecLin_apply, ← Matrix.GeneralLinearGroup.coe_toLin, map_pow,
          toLin_iwahoriRotation]
        exact rotationUnit_pow_apply hπ hr (Pi.single j 1) i
  change (iwahoriRotation hπ m ^ r : G) i j = (aElt blk b hπ * P e.symm) i j
  rw [hentry, mul_permutation_entry, hvalue]
  change _ = Matrix.diagonal (coarseScale π blk b) i (e.symm j)
  by_cases hij : shiftCoord hr i = j
  · rw [Matrix.diagonal_apply, ite_eq_left (heq.mpr hij), hij]
    simp
  · have hne : i ≠ e.symm j := fun h => hij (heq.mp h)
    rw [Matrix.diagonal_apply, ite_eq_right hne]
    simp [hij]

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ (GL (Fin (m + 1)) F) V)
variable (hρ : IsSmooth ρ)

private theorem compressedAction_cut_injective (b : ℕ) (hb : b ≤ m + 1) :
    Function.Injective (compressedAction ρ hρ I hI (Iwasawa.diagonalUnits (cutUnits hπ b))) := by
  obtain ⟨w, hw⟩ := rotation_pow_eq_cut_mul_permutation hπ b hb
  let z := iwahoriRotation hπ m ^ (m + 1 - b)
  have hz (g : G) (hg : g ∈ I) : z * g * z⁻¹ ∈ I :=
    (iwahoriRotation_pow_conj_mem_iwahori_iff hπ (Nat.sub_le (m + 1) b) g).mpr hg
  have hf : Iwasawa.diagonalUnits (cutUnits hπ b) = P w * z⁻¹ := by
    rw [diagonalUnits_cutUnits hπ b]
    change _ = P w * (iwahoriRotation hπ m ^ (m + 1 - b))⁻¹
    rw [hw]
    group
  rw [hf]
  let D := compressedAction ρ hρ I hI
  have he (x : fixedVectors ρ (I).toSubgroup) : D (P w * z⁻¹) x = D (P w) (D z⁻¹ x) := by
    apply Subtype.ext
    symm
    apply compressionMap_mul_of_factor ρ hρ I hI (P w) z⁻¹ _ x.val x.property
    intro k hk
    refine ⟨1, k, (one_mul k).symm, ?_, ?_⟩
    · rw [mul_one, mul_inv_cancel]
      exact (I).one_mem
    · simpa only [inv_inv] using hz k hk
  have hz' (x : fixedVectors ρ (I).toSubgroup) : (D z⁻¹ x).val = ρ z⁻¹ x.val := by
    exact compressionMap_of_normalizes ρ hρ I hI z⁻¹
      (by simpa only [inv_inv] using hz) x.val x.property
  intro x y h
  rw [he x, he y] at h
  have hxy := compressedAction_permutation_injective hπ ρ hρ w h
  have hv := congrArg Subtype.val hxy
  rw [hz' x, hz' y] at hv
  apply Subtype.ext
  have hcancel := congrArg (ρ z) hv
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    using hcancel

private theorem compressedAction_mul_cut_injective (d : Fin (m + 1) → Fˣ)
    (hd : Monotone fun i => valuation F (d i : F))
    (hinj : Function.Injective (compressedAction ρ hρ I hI (Iwasawa.diagonalUnits d)))
    (b : ℕ) (hb : b ≤ m + 1) :
    Function.Injective (compressedAction ρ hρ I hI (Iwasawa.diagonalUnits (d * cutUnits hπ b))) := by
  rw [map_mul]
  let D := compressedAction ρ hρ I hI
  let a := Iwasawa.diagonalUnits d
  let t := Iwasawa.diagonalUnits (cutUnits hπ (m := m) b)
  have he (x : fixedVectors ρ (I).toSubgroup) : D (a * t) x = D a (D t x) := by
    apply Subtype.ext
    symm
    apply compressionMap_mul_of_factor ρ hρ I hI a t _ x.val x.property
    dsimp only [t]
    rw [diagonalUnits_cutUnits hπ b]
    simpa only [inv_inv] using iwahori_factor_for_cut hπ d hd b
  intro x y h
  rw [he x, he y] at h
  exact compressedAction_cut_injective hπ ρ hρ b hb (hinj h)

private def orderedUnits (k : ℕ) (i : Fin (m + 1)) : Fˣ :=
  inverseUniformizer hπ ^ min k i.val

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem orderedUnits_succ (k : ℕ) :
    orderedUnits hπ (m := m) (k + 1) = orderedUnits hπ k * cutUnits hπ (k + 1) := by
  funext i
  by_cases hi : k + 1 ≤ i.val
  · simp [orderedUnits, cutUnits, hi, min_eq_left (show k ≤ i.val by omega), pow_succ]
  · simp [orderedUnits, cutUnits, hi, min_eq_right (show i.val ≤ k by omega),
      min_eq_right (show i.val ≤ k + 1 by omega)]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem monotone_orderedUnits (k : ℕ) :
    Monotone fun i : Fin (m + 1) => valuation F (orderedUnits hπ k i : F) := by
  intro i j hij
  simp only [orderedUnits, Units.val_pow_eq_pow_val, map_pow]
  exact pow_le_pow_right₀ (one_lt_valuation_inverseUniformizer hπ).le
    (min_le_min_left k hij)

private theorem compressedAction_mul_orderedUnits_injective (d : Fin (m + 1) → Fˣ)
    (hd : Monotone fun i => valuation F (d i : F))
    (hinj : Function.Injective (compressedAction ρ hρ I hI (Iwasawa.diagonalUnits d)))
    (k : ℕ) (hk : k ≤ m) :
    Function.Injective
      (compressedAction ρ hρ I hI (Iwasawa.diagonalUnits (d * orderedUnits hπ k))) := by
  induction k with
  | zero =>
    have hzero : orderedUnits hπ (m := m) 0 = 1 := by funext i; simp [orderedUnits]
    simpa only [hzero, mul_one] using hinj
  | succ k ih =>
    rw [orderedUnits_succ, ← mul_assoc]
    apply compressedAction_mul_cut_injective hπ ρ hρ
    · intro i j hij
      simp only [Pi.mul_apply, Units.val_mul, map_mul]
      exact mul_le_mul' (hd hij) (monotone_orderedUnits hπ k hij)
    · exact ih (Nat.le_of_succ_le hk)
    · exact hk.trans (Nat.le_succ m)

/-- There is a strictly contracting diagonal whose every nonnegative power has
injective compression on the standard Iwahori fixed space. -/
theorem exists_orderedDiagonal_compressedAction_pow_injective :
    ∃ d : Fin (m + 1) → Fˣ, StrictMono (fun i => valuation F (d i : F)) ∧
      ∀ r : ℕ, Function.Injective (compressedAction ρ hρ I hI (Iwasawa.diagonalUnits d ^ r)) := by
  let d := orderedUnits hπ (m := m) m
  have hd : StrictMono (fun i => valuation F (d i : F)) := by
    intro i j hij
    have hi : i.val ≤ m := by omega
    have hj : j.val ≤ m := by omega
    simp only [d, orderedUnits, min_eq_right hi, min_eq_right hj, Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_pow_right₀ (one_lt_valuation_inverseUniformizer hπ) hij
  refine ⟨d, hd, fun r => ?_⟩
  rw [← map_pow]
  induction r with
  | zero =>
    rw [pow_zero, map_one, compressedAction_one]
    exact fun _ _ h => h
  | succ r ih =>
    rw [pow_succ]
    apply compressedAction_mul_orderedUnits_injective hπ ρ hρ (d ^ r) _ ih m le_rfl
    intro i j hij
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
    exact pow_le_pow_left₀ zero_le (hd.monotone hij) _

end Langlands.Jacquet
