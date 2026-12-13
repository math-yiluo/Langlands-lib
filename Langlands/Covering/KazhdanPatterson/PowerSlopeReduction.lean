import Langlands.Covering.KazhdanPatterson.OrderedSlopeFloor
import Langlands.Covering.KazhdanPatterson.PowerSlopeRemainder

/-! # Compact representatives up to ordered block powers -/

noncomputable section

namespace Langlands.Jacquet

open GeneralLinear JacquetLanglands ValuativeRel _root_.Topology

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ} (B : BlockShape r) (ϖ : Fˣ) (n : ℕ)

/-- The compact representative set obtained by applying the bounded residual
block powers to a product of compact sets. -/
def slopePowerSet (Ω : ∀ i, Set (GeneralLinear (B.size i) F)) : Set (GeneralLinear r F) :=
  ⋃ p ∈ slopeRemainderBox n B.length,
    (fun z : B.Levi F => B.leviEmbedding F (B.blockScalarLevi F (fun i => ϖ ^ p i) * z)) ''
      Set.univ.pi Ω

theorem isCompact_slopePowerSet (Ω : ∀ i, Set (GeneralLinear (B.size i) F))
    (hΩ : ∀ i, IsCompact (Ω i)) : IsCompact (slopePowerSet B ϖ n Ω) := by
  refine (finite_slopeRemainderBox n B.length).isCompact_biUnion fun p _ => ?_
  exact (isCompact_univ_pi hΩ).image ((B.leviEmbeddingContinuous F).continuous.comp
    (continuous_const.mul continuous_id))

variable (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hn : 0 < n)

include hϖ hn in
private theorem exists_power_representatives :
    ∃ K : Set (GeneralLinear r F), IsCompact K ∧
      ∀ (E : Type) [Field E] [ValuativeRel E] (φ : F →+* E),
        (∀ a b, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b) →
        ∀ (ℓ : B.Levi F) (s : B.Levi E) (d : Fin r → Eˣ), IsRegularSlopeChamber B φ ℓ s d →
        ∃ (x y : B.Levi F) (a : Fin B.length → Fˣ) (s' : B.Levi E) (d' : Fin r → Eˣ),
          B.leviEmbedding F y ∈ K ∧ Monotone (fun i => valuation F (a i : F)) ∧
          IsRegularSlopeChamber B φ y s' d' ∧ x⁻¹ * ℓ * x = B.blockScalarLevi F (a ^ n) * y := by
  have hr : ∀ i : Fin B.length, ((ϖ : F) ^ B.size i) ≠ 0 := fun i => pow_ne_zero _ ϖ.ne_zero
  choose Ω hΩ hconj using fun i : Fin B.length =>
    exists_isCompact_conj_of_charpoly F (B.size i) (hr i)
  refine ⟨_, isCompact_slopePowerSet B ϖ n Ω hΩ, ?_⟩
  intro E _ _ φ hv ℓ s d h
  obtain ⟨k, hk, hf, hfloor⟩ := exists_ordered_slope_floor B φ hv ϖ hϖ ℓ s d h
  obtain ⟨t, p, hpbox, ht, hp, he, heq⟩ := exists_power_slope_remainder n hn k hk
  choose x hx using fun i => hconj i _ (hfloor i).1 (by rw [map_pow]; exact (hfloor i).2)
  let u := x⁻¹ * ℓ * x
  let s' := (fun i => Matrix.GeneralLinearGroup.map φ (x i))⁻¹ * s
  have hu : IsRegularSlopeChamber B φ u s' d :=
    ⟨conj_leviEmbedding_conj φ B ℓ s d h.diagonal x, h.injective, h.block, h.strict⟩
  let b := fun i => ϖ ^ (p i - k i)
  let a := fun i => ϖ ^ t i
  have hy := translate_slope_floors B φ hv ϖ hϖ u s' d hu k p hf hp (by
    intro i j hij hpij
    rw [he i, he j, heq i j hij hpij, hpij])
  refine ⟨x, B.blockScalarLevi F b * u, a, s', _, ?_, ?_, hy, ?_⟩
  · let z := B.blockScalarLevi F (fun i => ϖ ^ (-k i)) * u
    have hz : z ∈ Set.univ.pi Ω := by
      intro i _
      have hcomm : z i = (x i)⁻¹ * (GeneralLinear.scalar (ϖ ^ (-k i)) * ℓ i) * x i := by
        change GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i) = _
        rw [← mul_assoc, ← mul_assoc, Matrix.GeneralLinearGroup.scalar_commute]
        simp only [mul_assoc]
      rw [hcomm]
      exact hx i
    refine Set.mem_iUnion₂.mpr ⟨p, hpbox, z, hz, ?_⟩
    have hb : (fun i => ϖ ^ p i) * (fun i => ϖ ^ (-k i)) = b := by
      funext i
      simp only [Pi.mul_apply, b, sub_eq_add_neg, zpow_add]
    dsimp only [z]
    rw [← mul_assoc, ← map_mul, hb]
  · intro i j hij
    simp only [a, Units.val_zpow_eq_zpow_val, map_zpow₀]
    exact (zpow_right_strictAnti₀ (Iwasawa.valuation_pos (valuation F) ϖ) hϖ.1).antitone (ht hij)
  · have hab : a ^ n * b = 1 := by
      funext i
      simp only [a, b, Pi.mul_apply, Pi.pow_apply, Pi.one_apply, ← zpow_natCast,
        ← zpow_mul, ← zpow_add]
      rw [show t i * (n : ℤ) + (p i - k i) = 0 by have := he i; omega, zpow_zero]
    rw [← mul_assoc, ← map_mul, hab, map_one, one_mul]

include hϖ hn in
/-- Every regular semisimple conjugacy class contains a positive degree-power
translate of a regular slope chamber representative in a compact set for its shape. -/
theorem exists_power_slope_reduction (m : ℕ) :
    ∃ K : BlockShape (m + 1) → Set (GeneralLinear (m + 1) F), (∀ B, IsCompact (K B)) ∧
      ∀ g : GeneralLinear (m + 1) F, IsRegularSemisimple g →
        ∃ (E : Type) (_ : Field E) (_ : ValuativeRel E) (_ : TopologicalSpace E)
          (_ : IsNonarchimedeanLocalField E) (φ : F →+* E), IsClosedEmbedding φ ∧
          (∀ a b, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b) ∧
          ∃ (B : BlockShape (m + 1)) (P : GeneralLinear (m + 1) F) (y : B.Levi F)
            (a : Fin B.length → Fˣ) (s : B.Levi E) (d : Fin (m + 1) → Eˣ),
            B.leviEmbedding F y ∈ K B ∧ Monotone (fun i => valuation F (a i : F)) ∧
            IsRegularSlopeChamber B φ y s d ∧
            P⁻¹ * g * P = B.leviEmbedding F (B.blockScalarLevi F (a ^ n) * y) := by
  choose K hK hrep using fun B : BlockShape (m + 1) => exists_power_representatives B ϖ n hϖ hn
  refine ⟨K, hK, fun g hg => ?_⟩
  obtain ⟨E, _, _, _, _, φ, hφ, hv, B, P, _, d, ⟨ℓ, hℓ⟩, ⟨s, hs⟩, hd, hb, hl⟩ :=
    exists_slope_conjugation g hg
  have hdiag : (B.leviEmbedding E s)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F ℓ) *
      B.leviEmbedding E s = Iwasawa.diagonalUnits d := by rw [hs, hℓ]; exact hd
  have hreg : IsRegularSemisimple (B.leviEmbedding F ℓ) := by
    rw [hℓ, BaseChange.isRegularSemisimple_conj_iff]
    exact hg
  have h := (isRegularSemisimple_iff_injective_of_conj φ _ _ d hdiag).mp hreg
  obtain ⟨x, y, a, s', d', hy, ha, hc, he⟩ := hrep B E φ hv ℓ s d ⟨hdiag, h, hb, hl⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, φ, hφ, hv, B, P * B.leviEmbedding F x, y, a, s', d', hy, ha, hc, ?_⟩
  rw [← he, map_mul, map_mul, map_inv, hℓ]
  group

end Langlands.Jacquet
