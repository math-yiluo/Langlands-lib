import Langlands.Covering.KazhdanPatterson.RegularSlopeChamber

/-! # Half-open valuation intervals for block floors -/

noncomputable section

namespace Langlands.Jacquet

open GeneralLinear ValuativeRel

variable {F E : Type*} [Field F] [ValuativeRel F] [Field E] [ValuativeRel E]
  {r : ℕ} (B : BlockShape r) (φ : F →+* E)
  (hφ : ∀ a b, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b)
  (ϖ : Fˣ) (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)

/-- The diagonal entry in block `i` has slope in the half-open interval starting at `k i`. -/
def HasSlopeFloors (d : Fin r → Eˣ) (k : Fin B.length → ℤ) : Prop :=
  ∀ j, valuation E (φ (ϖ : F)) ^ (k (B.coordinateBlock j) + 1) < valuation E (d j : E) ∧
    valuation E (d j : E) ≤ valuation E (φ (ϖ : F)) ^ k (B.coordinateBlock j)

include hφ hϖ in
private theorem anti_uniformizer : StrictAnti fun a : ℤ => valuation E (φ (ϖ : F)) ^ a := by
  refine zpow_right_strictAnti₀ (Iwasawa.valuation_pos (valuation E)
    (Units.map φ.toMonoidHom ϖ)) ?_
  have h := hϖ.1
  rw [lt_iff_not_ge, ← (valuation F).map_one, ← valuation_map_le_iff φ hφ] at h
  rw [map_one, map_one] at h
  exact lt_of_not_ge h

include hφ hϖ in
private theorem entry_floor {s : ℕ} (hs : 0 < s) (A : GeneralLinear s F)
    (y : GeneralLinear s E) (d : Fin s → Eˣ)
    (hd : y⁻¹ * Matrix.GeneralLinearGroup.map φ A * y = Iwasawa.diagonalUnits d)
    (hb : ∀ i j, valuation E (d i : E) = valuation E (d j : E))
    (a : ℤ) (ha : valuation F A.val.det = valuation F (ϖ : F) ^ a) (j : Fin s) :
    valuation E (φ (ϖ : F)) ^ (a / (s : ℤ) + 1) < valuation E (d j : E) ∧
      valuation E (d j : E) ≤ valuation E (φ (ϖ : F)) ^ (a / (s : ℤ)) := by
  have hv : valuation E (φ A.val.det) = valuation E (φ ((ϖ : F) ^ a)) := by
    rw [← map_zpow₀] at ha
    exact le_antisymm ((valuation_map_le_iff φ hφ _ _).mpr ha.le)
      ((valuation_map_le_iff φ hφ _ _).mpr ha.ge)
  rw [map_det_eq_prod_of_conj φ A y d hd, map_prod,
    Finset.prod_congr rfl (fun x _ => hb x j), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_zpow₀, map_zpow₀] at hv
  have hs' : 0 < (s : ℤ) := by omega
  have hanti := anti_uniformizer φ hφ ϖ hϖ
  constructor
  · apply (pow_lt_pow_iff_left₀ zero_le zero_le hs.ne').mp
    rw [hv, ← zpow_natCast, ← zpow_mul]
    apply hanti
    have hmod := Int.emod_lt_of_pos a hs'
    rw [Int.emod_def] at hmod
    rw [add_mul, one_mul, mul_comm]
    omega
  · apply (pow_le_pow_iff_left₀ zero_le zero_le hs.ne').mp
    rw [hv, ← zpow_natCast, ← zpow_mul]
    exact hanti.antitone (Int.ediv_mul_le _ hs'.ne')

include hφ hϖ in
/-- Keep the exact interval information in addition to the compactness criteria of
`exists_blockFloor`. -/
theorem exists_ordered_slope_floor (y : B.Levi F) (s : B.Levi E) (d : Fin r → Eˣ)
    (h : IsRegularSlopeChamber B φ y s d) :
    ∃ k : Fin B.length → ℤ, Antitone k ∧ HasSlopeFloors B φ ϖ d k ∧ ∀ i,
      (∀ c, valuation F ((GeneralLinear.scalar (ϖ ^ (-k i)) * y i).val.charpoly.coeff c) ≤ 1) ∧
      valuation F (ϖ : F) ^ B.size i ≤ valuation F (GeneralLinear.scalar (ϖ ^ (-k i)) * y i).val.det := by
  let e := B.indexEquiv
  let D (i : Fin B.length) (j : Fin (B.size i)) := d (e ⟨i, j⟩)
  have hd (i) : (s i)⁻¹ * Matrix.GeneralLinearGroup.map φ (y i) * s i = Iwasawa.diagonalUnits (D i) :=
    conj_block_eq_diagonalUnits B φ y s d h.diagonal i
  have hcb : ∀ i j, B.coordinateBlock (e ⟨i, j⟩) = i := fun i j => by
    simp only [BlockShape.coordinateBlock, e, Equiv.symm_apply_apply]
  have hb (i) (j j' : Fin (B.size i)) : valuation E (D i j : E) = valuation E (D i j' : E) :=
    h.block _ _ (by rw [hcb, hcb])
  choose a ha using fun i => hϖ.2 _ (Matrix.GeneralLinearGroup.det (y i)).ne_zero
  let k (i) := a i / (B.size i : ℤ)
  have hf : HasSlopeFloors B φ ϖ d k := by
    intro j
    obtain ⟨⟨i, u⟩, rfl⟩ := e.surjective j
    rw [hcb]
    exact entry_floor φ hφ ϖ hϖ (B.positive i) (y i) (s i) (D i) (hd i) (hb i) (a i) (ha i) u
  refine ⟨k, ?_, hf, fun i => block_floor φ hφ (B.positive i) (y i) (s i) (D i)
    (hd i) (hb i) ϖ hϖ.1 (a i) (ha i)⟩
  intro i j hij
  rcases hij.eq_or_lt with he | hl
  · rw [he]
  let u := e ⟨i, ⟨0, B.positive i⟩⟩
  let v := e ⟨j, ⟨0, B.positive j⟩⟩
  have hu : B.coordinateBlock u = i := hcb _ _
  have hv : B.coordinateBlock v = j := hcb _ _
  have hlt := (hf u).1.trans_le ((h.strict u v (by rwa [hu, hv])).le.trans (hf v).2)
  rw [hu, hv] at hlt
  have := (anti_uniformizer φ hφ ϖ hϖ).lt_iff_gt.mp hlt
  omega

include hφ hϖ in
/-- Translating the floors from `k` to `p` preserves the chamber if the new floors
are weakly decreasing and every tie among them was already a tie in `k`. -/
theorem translate_slope_floors (y : B.Levi F) (s : B.Levi E) (d : Fin r → Eˣ)
    (h : IsRegularSlopeChamber B φ y s d) (k p : Fin B.length → ℤ)
    (hf : HasSlopeFloors B φ ϖ d k) (hp : Antitone p)
    (heq : ∀ i j, i ≤ j → p i = p j → k i = k j) :
    let a := fun i => ϖ ^ (p i - k i)
    IsRegularSlopeChamber B φ (B.blockScalarLevi F a * y) s (translatedDiagonal B φ a d) := by
  intro a
  apply h.translate
  let w := valuation E (φ (ϖ : F))
  have hw : 0 < w := Iwasawa.valuation_pos (valuation E) (Units.map φ.toMonoidHom ϖ)
  have hd (i) : valuation E (translatedDiagonal B φ a d i : E) =
      w ^ (p (B.coordinateBlock i) - k (B.coordinateBlock i)) * valuation E (d i : E) := by
    change valuation E (φ ((ϖ ^ (p (B.coordinateBlock i) - k (B.coordinateBlock i)) : Fˣ) : F) * (d i : E)) = _
    rw [map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀]
  intro i j hij
  rw [hd, hd]
  rcases (hp hij.le).eq_or_lt with he | hl
  · rw [heq _ _ hij.le he.symm, he]
    exact mul_lt_mul_of_pos_left (h.strict i j hij) (zpow_pos hw _)
  · have hi := mul_le_mul_of_nonneg_left (hf i).2
      (zpow_pos hw (p (B.coordinateBlock i) - k (B.coordinateBlock i))).le
    have hj := mul_lt_mul_of_pos_left (hf j).1
      (zpow_pos hw (p (B.coordinateBlock j) - k (B.coordinateBlock j)))
    change _ ≤ w ^ _ * w ^ k (B.coordinateBlock i) at hi
    change w ^ _ * w ^ (k (B.coordinateBlock j) + 1) < _ at hj
    rw [← zpow_add₀ hw.ne', sub_add_cancel] at hi
    rw [← zpow_add₀ hw.ne', ← add_assoc, sub_add_cancel] at hj
    exact hi.trans_lt (((anti_uniformizer φ hφ ϖ hϖ).antitone (Int.add_one_le_of_lt hl)).trans_lt hj)

end Langlands.Jacquet
