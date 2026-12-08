import Langlands.BaseChange.CompactSlopeCutoff
import Langlands.Representation.Jacquet.SlopeConjugation
import Langlands.Representation.Jacquet.SlopeDiscriminant
import Langlands.Representation.Jacquet.SlopeFloor

/-! # Ordered slope chambers in block Levi groups -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Jacquet JacquetLanglands ValuativeRel _root_.Topology

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] {n : ℕ} (B : BlockShape n)

/-- In the slope chamber each block has one slope and the slopes are ordered so that
the upper unipotent radical is contracted. The witnesses record the valuations of
the block determinants. -/
def compactJacquetSlopeChamber : Set (B.Levi F) :=
  {m | ∃ a : Fin B.length → Fˣ,
    (∀ i, m i ∈ compactSlopeSet (B.size i) (a i)⁻¹ (B.size i)) ∧
    ∀ i j, i < j →
      valuation F ((a i : F) ^ B.size j) < valuation F ((a j : F) ^ B.size i)}

variable {E : Type v} [Field E] [ValuativeRel E]

private theorem valuation_lt_iff_cross_powers (φ : F →+* E)
    (hφ : ∀ a b, vle (φ a) (φ b) ↔ vle a b) {s t : ℕ} (hs : s ≠ 0) (ht : t ≠ 0)
    (a b : F) (x y : E)
    (ha : valuation E (φ a) = valuation E x ^ s)
    (hb : valuation E (φ b) = valuation E y ^ t) :
    valuation F (a ^ t) < valuation F (b ^ s) ↔ valuation E x < valuation E y := by
  rw [lt_iff_not_ge, ← valuation_map_le_iff φ hφ, ← lt_iff_not_ge]
  rw [map_pow, map_pow, map_pow, map_pow, ha, hb, ← pow_mul, ← pow_mul, mul_comm t s]
  exact pow_lt_pow_iff_left₀ zero_le zero_le (Nat.mul_ne_zero hs ht)

/-- In any valuation-compatible block diagonalization the chamber criterion is equality
of valuations within each block and strict increase across the blocks. -/
theorem mem_compactJacquetSlopeChamber_iff_diagonal (φ : F →+* E)
    (hφ : ∀ a b, vle (φ a) (φ b) ↔ vle a b) (m : B.Levi F) (s : B.Levi E)
    (d : Fin n → Eˣ)
    (hd : (B.leviEmbedding E s)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F m) *
      B.leviEmbedding E s = Iwasawa.diagonalUnits d) :
    m ∈ compactJacquetSlopeChamber B ↔
      (∀ x y, B.coordinateBlock x = B.coordinateBlock y →
        valuation E (d x : E) = valuation E (d y : E)) ∧
      (∀ x y, B.coordinateBlock x < B.coordinateBlock y →
        valuation E (d x : E) < valuation E (d y : E)) := by
  let e (i : Fin B.length) (r : Fin (B.size i)) := d (B.indexEquiv ⟨i, r⟩)
  have he (i : Fin B.length) (a : Fˣ) :
      m i ∈ compactSlopeSet (B.size i) a⁻¹ (B.size i) ↔
        ∀ r, valuation E (φ (a : F)) = valuation E (e i r : E) ^ B.size i := by
    rw [mem_compactSlopeSet_iff_diagonal φ hφ _ _ _ _ _ (conj_block_eq_diagonalUnits B φ m s d hd i)]
    refine forall_congr' fun r => ?_
    simp only [Units.val_inv_eq_inv_val, map_inv₀, map_mul, map_pow]
    exact inv_mul_eq_one₀ ((valuation E).ne_zero_iff.mpr ((map_ne_zero φ).mpr a.ne_zero))
  constructor
  · rintro ⟨a, hmem, hlt⟩
    have hv (i : Fin B.length) (r : Fin (B.size i)) := (he i (a i)).mp (hmem i) r
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
      obtain ⟨⟨j, q⟩, rfl⟩ := B.indexEquiv.surjective y
      simp only [B.coordinateBlock_indexEquiv] at hxy
      subst j
      exact (pow_left_inj₀ zero_le zero_le (B.positive i).ne').1 ((hv i r).symm.trans (hv i q))
    · intro x y hxy
      obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
      obtain ⟨⟨j, q⟩, rfl⟩ := B.indexEquiv.surjective y
      simp only [B.coordinateBlock_indexEquiv] at hxy
      exact (valuation_lt_iff_cross_powers φ hφ (B.positive i).ne' (B.positive j).ne'
        (a i : F) (a j : F) (e i r : E) (e j q : E) (hv i r) (hv j q)).mp (hlt i j hxy)
  · rintro ⟨hblock, hlt⟩
    let a (i : Fin B.length) := determinant (m i)
    have hv (i : Fin B.length) (r : Fin (B.size i)) :
        valuation E (φ (a i : F)) = valuation E (e i r : E) ^ B.size i := by
      change valuation E (φ (m i).val.det) = _
      rw [map_det_block_eq_prod B φ m s d hd i, map_prod]
      have h (q : Fin (B.size i)) : valuation E (e i q : E) = valuation E (e i r : E) :=
        hblock _ _ (by simp only [B.coordinateBlock_indexEquiv])
      calc
        ∏ q : Fin (B.size i), valuation E (e i q : E) =
            ∏ _q : Fin (B.size i), valuation E (e i r : E) := Finset.prod_congr rfl fun q _ => h q
        _ = _ := by simp
    refine ⟨a, fun i => (he i (a i)).mpr (hv i), ?_⟩
    intro i j hij
    let r : Fin (B.size i) := ⟨0, B.positive i⟩
    let q : Fin (B.size j) := ⟨0, B.positive j⟩
    exact (valuation_lt_iff_cross_powers φ hφ (B.positive i).ne' (B.positive j).ne'
      (a i : F) (a j : F) (e i r : E) (e j q : E) (hv i r) (hv j q)).mpr
      (hlt _ _ (by simpa only [B.coordinateBlock_indexEquiv] using hij))

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The spectral chamber is open in the product Levi. Fixing suitable rescaling scalars
gives an open neighborhood defined by the equal-slope cutoffs in the individual blocks. -/
theorem isOpen_compactJacquetSlopeChamber : IsOpen (compactJacquetSlopeChamber (F := F) B) := by
  rw [isOpen_iff_mem_nhds]
  rintro m ⟨a, hm, ha⟩
  let U := ⋂ i : Fin B.length, (fun x : B.Levi F => x i) ⁻¹'
    compactSlopeSet (B.size i) (a i)⁻¹ (B.size i)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    (isClopen_compactSlopeSet _ _ _).isOpen.preimage (continuous_apply i)
  apply Filter.mem_of_superset (hU.mem_nhds (Set.mem_iInter.mpr hm))
  exact fun x hx => ⟨a, Set.mem_iInter.mp hx, ha⟩

/-- Every regular semisimple element lies in the conjugation saturation of an ordered
slope chamber of a standard block Levi. -/
def CompactJacquetSlopeCoverStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (g : GeneralLinear n F),
    IsRegularSemisimple g →
    ∃ (B : BlockShape n) (p : GeneralLinear n F) (m : B.Levi F),
      m ∈ compactJacquetSlopeChamber B ∧ p⁻¹ * g * p = B.leviEmbedding F m

theorem compactJacquetSlopeCover : CompactJacquetSlopeCoverStatement.{u} := by
  intro F _ _ _ _ n g hg
  obtain ⟨E, _, _, _, _, φ, _, hφ, B, p, q, d, hm, hs, hd, heq, hlt⟩ :=
    exists_slope_conjugation g hg
  obtain ⟨m, hm⟩ := hm
  obtain ⟨s, hs⟩ := hs
  refine ⟨B, p, m, ?_, hm.symm⟩
  rw [← hm, ← hs] at hd
  exact (mem_compactJacquetSlopeChamber_iff_diagonal B φ hφ m s d hd).mpr ⟨heq, hlt⟩

end Langlands.BaseChange
