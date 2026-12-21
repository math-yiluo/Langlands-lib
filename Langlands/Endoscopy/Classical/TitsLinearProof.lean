import Langlands.Endoscopy.Classical.TitsLinear
import Langlands.Endoscopy.Classical.TitsProductProof
import Langlands.Endoscopy.Classical.TitsUnitaryProof

/-! # The pinned lifts of arbitrary general linear block permutations -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Linear

open GeneralLinear GenericIntertwining NormalizedIntertwining Geometric CuspidalSupport
open scoped Langlands.PadicField.CanonicalLocalField

universe u

variable {n : ℕ} (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))

private theorem positive_iff (r : Lattice n) :
    r ∈ positive .linear n ↔ ∃ i j : Fin n, i < j ∧ axis i - axis j = r := by
  simp [positive]

private theorem standard : (level B).Standard := by
  refine ⟨?_, ?_, rfl⟩
  · intro r hr
    obtain ⟨i, j, hij, rfl⟩ := (positive_iff r).mp hr
    simp only [sub_dotProduct, axis, single_dotProduct, one_mul, level, sub_nonneg,
      neg_le_neg_iff, Int.ofNat_le]
    exact blockIndex_monotone B hij.le
  · exact Finset.image_id

private theorem pos_iff (r : Lattice n) :
    r ∈ (level B).pos ↔ ∃ i j : Fin n, (i < j ∧ blockIndex B i = blockIndex B j) ∧
      axis i - axis j = r := by
  have zero_iff (i j : Fin n) : dotProduct (axis i - axis j) (level B).level = 0 ↔
      blockIndex B i = blockIndex B j := by
    simp only [sub_dotProduct, axis, single_dotProduct, one_mul, sub_eq_zero, level,
      neg_inj, Int.ofNat_inj, blockIndex, Fin.ext_iff]
  rw [Levi.pos, Finset.mem_filter, positive_iff]
  constructor
  · rintro ⟨⟨i, j, hij, rfl⟩, h⟩
    exact ⟨i, j, ⟨hij, (zero_iff i j).mp h⟩, rfl⟩
  · rintro ⟨i, j, ⟨hij, h⟩, rfl⟩
    exact ⟨⟨i, j, hij, rfl⟩, (zero_iff i j).mpr h⟩

private theorem ordered_pair (i j : Fin n) :
    (i < j ∧ blockIndex B i = blockIndex B j) ↔
      (coordinatePerm B σ i < coordinatePerm B σ j ∧
       blockIndex (permutedShape B σ) (coordinatePerm B σ i) =
       blockIndex (permutedShape B σ) (coordinatePerm B σ j)) := by
  have hm := (isMinimalRepresentative_iff _ _ _).mp
    (isMinimalRepresentative_blockPermutation B σ⁻¹)
  constructor
  · rintro ⟨h, e⟩
    exact ⟨hm.1 _ _ e h, by rw [blockIndex_coordinatePerm, blockIndex_coordinatePerm, e]⟩
  · rintro ⟨h, e⟩
    have h' := hm.2 _ _ e h
    rw [blockIndex_coordinatePerm, blockIndex_coordinatePerm] at e
    exact ⟨by simpa only [coordinatePerm, Equiv.symm_apply_apply] using h', σ.injective e⟩

/-- Reordering whole blocks transports exactly the positive Levi coroots. -/
theorem relative : (level B).Relative (level (permutedShape B σ)) (action B σ) := by
  have diff (i j : Fin n) : (action B σ).act (axis i - axis j) =
      axis (coordinatePerm B σ i) - axis (coordinatePerm B σ j) := by
    rw [map_sub, Coroot.act_axis, Coroot.act_axis]
    rfl
  refine ⟨fun _ _ => rfl, fun _ => rfl, Finset.ext fun r => ?_⟩
  rw [Finset.mem_image, pos_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨i, j, h, rfl⟩ := (pos_iff B s).mp hs
    exact ⟨_, _, (ordered_pair B σ i j).mp h, (diff i j).symm⟩
  · rintro ⟨k, l, h, rfl⟩
    obtain ⟨i, rfl⟩ := (coordinatePerm B σ).surjective k
    obtain ⟨j, rfl⟩ := (coordinatePerm B σ).surjective l
    exact ⟨_, (pos_iff B _).mpr ⟨i, j, (ordered_pair B σ i j).mpr h, rfl⟩, diff i j⟩

/-- The signed actions compose without a restriction on the lengths. -/
theorem action_mul (τ : Equiv.Perm (Fin B.length)) :
    action B (τ * σ) = (action (permutedShape B σ) τ).comp (action B σ) := by
  exact Signed.ext (coordinatePerm_mul B σ τ) rfl

private theorem constant_on_blocks (x : (level B).splitCenter) (i j : Fin n)
    (h : blockIndex B i = blockIndex B j) : x.val i = x.val j := by
  have aux (a b : Fin n) (hab : a < b) (he : blockIndex B a = blockIndex B b) :
      x.val a = x.val b := by
    have hp := (pos_iff B (axis a - axis b)).mpr ⟨a, b, ⟨hab, he⟩, rfl⟩
    simpa only [sub_dotProduct, axis, single_dotProduct, one_mul, sub_eq_zero] using
      x.property.2 _ hp
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact aux i j hij h
  · rfl
  · exact (aux j i hji h.symm).symm

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private theorem off_block {m : GeneralLinear n F.Carrier} (hm : m ∈ B.leviSubgroup F.Carrier)
    {i j : Fin n} (h : blockIndex B i ≠ blockIndex B j) : m i j = 0 := by
  apply B.apply_eq_zero_of_mem_leviSubgroup hm
  simpa only [Unnormalized.coordinateBlock_eq_blockIndex] using h

/-- Diagonal powers of units realize the integral split central lattice. -/
theorem realizes : (frame F n).Realizes (level B) (BlockModels.standard F B) F.Carrier := by
  refine ⟨⟨fun _ _ h => Units.ext h, rfl, fun _ _ => rfl⟩, standard B, ?_⟩
  intro x
  let f : F.Carrierˣ →* (Fin n → F.Carrier) :=
    { toFun t i := t.val ^ x.val i
      map_one' := by ext i; simp
      map_mul' := by intro s t; ext i; simp [mul_zpow] }
  let g : F.Carrierˣ →* GeneralLinear n F.Carrier :=
    ((Matrix.diagonalRingHom (Fin n) F.Carrier).toMonoidHom.comp f).toHomUnits
  have hg (t) : (g t).val = Matrix.diagonal (fun i => t.val ^ x.val i) := rfl
  have hm (t) : g t ∈ (BlockModels.standard F B).M := by
    apply B.mem_leviSubgroup_of_apply_eq_zero
    intro i j h
    rw [hg, Matrix.diagonal_apply_ne _ (fun he => h (congrArg B.coordinateBlock he))]
  let c := g.codRestrict (BlockModels.standard F B).M hm
  have hcomm (t) (m : (BlockModels.standard F B).M) : Commute (c t) m := by
    apply Subtype.ext
    apply Units.ext
    change (g t).val * m.val.val = m.val.val * (g t).val
    rw [hg]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : blockIndex B i = blockIndex B j
    · rw [constant_on_blocks B x i j h, mul_comm]
    · rw [off_block B F m.property h, mul_zero, zero_mul]
  refine ⟨c, ?_, fun t => ⟨Subgroup.mem_top _, fun m _ => hcomm t m⟩,
    Subgroup.mem_center_iff.mpr fun m => (hcomm _ m).symm⟩
  intro t
  change (g t).val = Matrix.diagonal (fun i : Fin n => t.val ^ exponent .linear x.val i)
  rw [hg]
  congr 1
  funext i
  simp [exponent, i.isLt]

/-- Both triangularity and diagonality transport under the existing block lift. -/
theorem based : (frame F n).Based (BlockModels.standard F B)
    (BlockModels.standard F (permutedShape B σ)) (BlockModels.weyl F B σ).rep := by
  constructor
  · intro m
    simpa only [frame, inf_top_eq] using (BlockModels.weyl F B σ).carries m
  intro m hm
  let w := coordinatePerm B σ
  have hz (i j : Fin n) : (titsLift F w * m * (titsLift F w)⁻¹) (w i) (w j) = 0 ↔
      m i j = 0 := by simp [titsLift_conj_entry, titsDiagonalEntry]
  constructor
  · constructor
    · intro hu k l hlk
      obtain ⟨i, rfl⟩ := w.surjective k
      obtain ⟨j, rfl⟩ := w.surjective l
      apply (hz i j).mpr
      by_cases h : blockIndex B i = blockIndex B j
      · apply hu i j
        refine ((ordered_pair B σ j i).mpr ⟨hlk, ?_⟩).1
        rw [blockIndex_coordinatePerm, blockIndex_coordinatePerm, h]
      · exact off_block B F hm.1 h
    · intro hu i j hji
      by_cases h : blockIndex B i = blockIndex B j
      · exact (hz i j).mp (hu (w i) (w j) ((ordered_pair B σ j i).mp ⟨hji, h.symm⟩).1)
      · exact off_block B F hm.1 h
  · constructor
    · intro hd k l hkl
      obtain ⟨i, rfl⟩ := w.surjective k
      obtain ⟨j, rfl⟩ := w.surjective l
      exact (hz i j).mpr (hd i j (mt (congrArg w) hkl))
    · intro hd i j hij
      exact (hz i j).mp (hd (w i) (w j) (w.injective.ne hij))

/-- With no flips, the type A crossing number is the source column Tits exponent. -/
theorem weyl_matrix : (BlockModels.weyl F B σ).rep.val = matrix .linear F.Carrier (action B σ) :=
  (Unitary.matrix_eq_lift F (a := action B σ) (fun _ _ => rfl)).symm

/-- The GL block model, including the source central correction for every product. -/
theorem block : BlockStatement.{u} := by
  intro p hp F n B
  let := SplitBC.padic_charZero F
  have h := realizes B F
  refine ⟨h, fun σ => ⟨relative B σ, based B σ F, weyl_matrix B σ F, ?_⟩⟩
  intro τ
  refine ⟨action_mul B σ τ, ?_⟩
  have prod := productLaw .linear n F.Carrier F.Carrier (GeneralLinear n F.Carrier)
    (frame F n) (level B) (level (permutedShape B σ))
    (level (permutedShape (permutedShape B σ) τ)) (BlockModels.standard F B) h
    (standard _) (standard _) _ _ (relative B σ) (relative (permutedShape B σ) τ)
  exact prod.2.2 _ _ _ _ _ (weyl_matrix B σ F) (weyl_matrix (permutedShape B σ) τ F)
    (by rw [← action_mul]; exact weyl_matrix B (τ * σ) F)

end Langlands.Endoscopy.ClassicalTits.Linear
