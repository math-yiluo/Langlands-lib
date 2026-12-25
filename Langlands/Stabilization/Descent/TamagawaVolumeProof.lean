import Langlands.Stabilization.Descent.TamagawaVolume
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Ring

/-! # Counting the exact-sequence fibres and integrating on the image -/

namespace Langlands.Stabilization.Descent

open MeasureTheory Set

universe u v

private theorem integral_kernel_count {F A T U W : Type*}
    [CommGroup F] [CommGroup A] [CommGroup T] (f : F →* A) (g : A →* T)
    (K : Subgroup A) (π : U → K.comap f) (hex : f.range = g.ker)
    (hπ : ∀ y, Nonempty ({x : U // π x = y} ≃ W)) :
    Nat.card U = Nat.card (g.comp K.subtype).ker * Nat.card {x : U // f (π x).val = 1} := by
  let φ : K.comap f →* K :=
    (f.comp (K.comap f).subtype).codRestrict K (fun x => x.property)
  have hrange : φ.range = (g.comp K.subtype).ker := by
    ext x
    change (∃ y, φ y = x) ↔ x.val ∈ g.ker
    rw [← hex]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, rfl⟩
    · rintro ⟨y, hy⟩
      exact ⟨⟨y, show f y ∈ K from hy.symm ▸ x.property⟩, Subtype.ext hy⟩
  let e : U ≃ K.comap f × W := (Equiv.sigmaFiberEquiv π).symm.trans
    ((Equiv.sigmaCongrRight (fun y => (hπ y).some)).trans (Equiv.sigmaEquivProd _ _))
  let eB : {x : U // f (π x).val = 1} ≃ φ.ker × W :=
    (e.subtypeEquiv (q := fun z => z.1 ∈ φ.ker) (by
      intro x
      change (φ (π x)).val = (1 : K).val ↔ φ (π x) = 1
      exact Subtype.ext_iff.symm)).trans Equiv.prodSubtypeFstEquivSubtypeProd
  rw [Nat.card_congr e, Nat.card_congr eB, Nat.card_prod, Nat.card_prod,
    Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hrange, mul_assoc]

private theorem integral_fibres {A T : Type*} [CommGroup A] [CommGroup T]
    [MeasurableSpace T] (g : A →* T) (K : Subgroup A) (ν : Measure T)
    (hm : MeasurableSet (K.map g : Set T)) :
    (∫ t, (Nat.card {a : K // g a.val = t} : ℝ) ∂ν) =
      ν.real (K.map g : Set T) * Nat.card (g.comp K.subtype).ker := by
  classical
  rw [← smul_eq_mul, ← integral_indicator_const _ hm]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ K.map g
  · rw [indicator_of_mem ht]
    obtain ⟨x, hx, rfl⟩ := ht
    exact congrArg Nat.cast (Nat.card_congr ((g.comp K.subtype).fiberEquivKer ⟨x,hx⟩))
  · rw [indicator_of_notMem ht]
    let _ : IsEmpty {a : K // g a.val = t} :=
      ⟨fun a => ht ⟨a.val.val, a.val.property, a.property⟩⟩
    simp

private theorem volume_ratio {p u b m k w z i t d : ℝ} (hu : u ≠ 0) (hb : b ≠ 0)
    (ht : t ≠ 0) (hvol : m * u = k * b) (hidx : p * m = w) (hk : k * z = 1)
    (hw : w * t = i * b * d) : p / u = i / t * d * z := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hu ht]
  apply mul_right_cancel₀ hb
  calc
    p * t * b = p * t * (k * z) * b := by rw [hk, mul_one]
    _ = p * t * z * (k * b) := by ring
    _ = p * m * t * z * u := by rw [← hvol]; ring
    _ = i * d * z * u * b := by rw [hidx, hw]; ring

/-- Counting the lifted classes and using left invariance on the compact target. -/
theorem tamagawaVolume : TamagawaVolumeStatement.{u,v} := by
  intro F A T _ _ _ _ _ _ f g K μ ν _ _ U W _ _ _ _ π V _ C _ _ P _ d τI τG
    hex hπ hi hm hP hint hlocal hτ B htotal
  have hcount : Nat.card U = Nat.card (g.comp K.subtype).ker * Nat.card B :=
    integral_kernel_count f g K π hex hπ
  have hvol : ν.real (K.map g : Set T) * Nat.card U = μ.real (K : Set A) * Nat.card B := by
    rw [hint, integral_fibres g K ν hm, hcount, Nat.cast_mul, mul_assoc]
  have hidx : (Nat.card P : ℝ) * ν.real (K.map g : Set T) = ν.real univ := by
    have h := congrArg ENNReal.toReal (MeasureTheory.Subgroup.index_mul_measure (K.map g) hm ν)
    rwa [hP, Measure.real, Measure.real, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  have hu : Nat.card U ≠ 0 := Nat.card_pos.ne'
  have hb : Nat.card B ≠ 0 := fun h => hu (by rw [hcount, h, mul_zero])
  exact ⟨hcount, hvol, volume_ratio (Nat.cast_ne_zero.mpr hu) (Nat.cast_ne_zero.mpr hb)
    hτ hvol hidx hlocal htotal⟩

end Langlands.Stabilization.Descent
