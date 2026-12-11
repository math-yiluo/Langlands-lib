import Langlands.Shimura.Unitary.UnitaryOrdinaryConjugacy
import Langlands.Shimura.Unitary.SimilitudeCentralizerPoints

/-! # Gram parameters for ordinary similitude conjugacy -/

noncomputable section

open Langlands.CentralSimple
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution

variable {k A : Type} [CommRing k] [Ring A] [Algebra k A] (σ : AlgebraInvolution k A)

private theorem scalar_leftGram_mul (x y : Aˣ) (c : kˣ) (h : σ.leftGram y = scalarUnits c) :
    σ.leftGram (x * y) = scalarUnits c * σ.leftGram x := by
  rw [leftGram_mul, h, ← (scalarUnits_commute c x).eq, mul_assoc]
  rfl

/-- Conjugation of a similitude by an algebra unit whose Gram centralizes
the original unit preserves the similitude equation and the multiplier. -/
def conjugateByWithGram (a : σ.similitudes) (x : Aˣ)
    (hx : Commute (σ.leftGram x) (σ.underlyingUnit a)) : σ.similitudes := by
  let g := σ.underlyingUnit a
  let c : Aˣ := scalarUnits (σ.multiplier a)
  have hg : g * σ.units g = c := (σ.mem_similitudes_iff_units a.val).mp a.property
  refine ⟨(x⁻¹ * g * x, σ.multiplier a), (σ.mem_similitudes_iff_units _).mpr ?_⟩
  change (x⁻¹ * g * x) * σ.units (x⁻¹ * g * x) = c
  calc
    _ = x⁻¹ * (g * σ.leftGram x) * σ.units g * (σ.units x)⁻¹ := by
      simp only [units_mul, units_inv, leftGram, mul_assoc]
    _ = x⁻¹ * (σ.leftGram x * g) * σ.units g * (σ.units x)⁻¹ := by rw [hx.eq]
    _ = x⁻¹ * σ.leftGram x * (g * σ.units g) * (σ.units x)⁻¹ := by simp only [mul_assoc]
    _ = (σ.units x) * c * (σ.units x)⁻¹ := by
      rw [hg]
      simp only [leftGram, mul_assoc, inv_mul_cancel_left]
    _ = _ := by
      rw [← (scalarUnits_commute _ _).eq, mul_assoc, mul_inv_cancel, mul_one]

@[simp]
theorem underlyingUnit_conjugateByWithGram (a : σ.similitudes) (x : Aˣ)
    (hx : Commute (σ.leftGram x) (σ.underlyingUnit a)) :
    σ.underlyingUnit (σ.conjugateByWithGram a x hx) = x⁻¹ * σ.underlyingUnit a * x :=
  rfl

@[simp]
theorem multiplier_conjugateByWithGram (a : σ.similitudes) (x : Aˣ)
    (hx : Commute (σ.leftGram x) (σ.underlyingUnit a)) :
    σ.multiplier (σ.conjugateByWithGram a x hx) = σ.multiplier a :=
  rfl

@[simp]
theorem conjugateByWithGram_one (a : σ.similitudes)
    (h : Commute (σ.leftGram 1) (σ.underlyingUnit a)) :
    σ.conjugateByWithGram a 1 h = a := by
  apply Subtype.ext
  apply Prod.ext
  · change (1 : Aˣ)⁻¹ * σ.underlyingUnit a * 1 = σ.underlyingUnit a
    simp
  · rfl

private theorem conjugates_eq_iff (g x y : Aˣ) :
    x⁻¹ * g * x = y⁻¹ * g * y ↔ Commute (y * x⁻¹) g := by
  constructor
  · intro h
    change (y * x⁻¹) * g = g * (y * x⁻¹)
    calc
      _ = y * (x⁻¹ * g * x) * x⁻¹ := by group
      _ = _ := by rw [h]; group
  · intro h
    calc
      _ = y⁻¹ * ((y * x⁻¹) * g) * x := by group
      _ = _ := by rw [h.eq]; group

/-- Among the similitudes obtained by algebra conjugacy, conjugacy by a
similitude is congruence of the Gram by a centralizer unit and a scalar. -/
theorem isConj_conjugateByWithGram_iff (a : σ.similitudes) {x y : Aˣ}
    (hx : Commute (σ.leftGram x) (σ.underlyingUnit a))
    (hy : Commute (σ.leftGram y) (σ.underlyingUnit a)) :
    IsConj (σ.conjugateByWithGram a x hx) (σ.conjugateByWithGram a y hy) ↔
      ∃ (c : kˣ) (b : Aˣ), Commute b (σ.underlyingUnit a) ∧
        σ.leftGram y = scalarUnits c * (b * σ.leftGram x * σ.units b) := by
  let g := σ.underlyingUnit a
  constructor
  · intro h
    obtain ⟨w, hw⟩ := isConj_iff.mp h
    let z := σ.underlyingUnit w⁻¹
    have hW := congrArg (σ.underlyingUnit) hw
    simp only [_root_.map_mul, _root_.map_inv, underlyingUnit_conjugateByWithGram] at hW
    change z⁻¹ * (x⁻¹ * g * x) * z = y⁻¹ * g * y at hW
    let b := y * (x * z)⁻¹
    have hxy : (x * z)⁻¹ * g * (x * z) = y⁻¹ * g * y := by
      calc
        _ = z⁻¹ * (x⁻¹ * g * x) * z := by group
        _ = _ := hW
    have hb : b * (x * z) = y := by simp [b, mul_assoc]
    let c := σ.multiplier w⁻¹
    have hz : σ.leftGram z = scalarUnits c := (σ.mem_similitudes_iff_units _).mp (w⁻¹).property
    refine ⟨c, b, (conjugates_eq_iff g (x * z) y).mp hxy, ?_⟩
    rw [← hb, leftGram_mul, scalar_leftGram_mul σ x z c hz]
    calc
      _ = (b * scalarUnits c) * (σ.leftGram x * σ.units b) := by simp only [mul_assoc]
      _ = _ := by rw [← (scalarUnits_commute c b).eq]; simp only [mul_assoc]
  · rintro ⟨c, b, hb, h⟩
    let q := b * x
    let z := q⁻¹ * y
    have hy' : y = q * z := by simp [z]
    have hz : σ.leftGram z = scalarUnits c := by
      have hq : q⁻¹ * σ.leftGram q * σ.units q⁻¹ = 1 := by
        simp only [leftGram, units_inv]
        group
      change σ.leftGram (q⁻¹ * y) = _
      rw [leftGram_mul, h, ← leftGram_mul]
      change q⁻¹ * (scalarUnits c * σ.leftGram q) * σ.units q⁻¹ = _
      calc
        _ = (q⁻¹ * scalarUnits c) * σ.leftGram q * σ.units q⁻¹ := by simp only [mul_assoc]
        _ = scalarUnits c * (q⁻¹ * σ.leftGram q * σ.units q⁻¹) := by
          rw [← (scalarUnits_commute c q⁻¹).eq]
          simp only [mul_assoc]
        _ = _ := by rw [hq, mul_one]
    let w : σ.similitudes := ⟨(z, c), (σ.mem_similitudes_iff_units _).mpr hz⟩
    refine isConj_iff.mpr ⟨w⁻¹, ?_⟩
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change z⁻¹ * (x⁻¹ * g * x) * z = y⁻¹ * g * y
      rw [hy']
      have hxy : x⁻¹ * g * x = q⁻¹ * g * q := by
        apply (conjugates_eq_iff g x q).mpr
        simpa [q, mul_assoc] using hb
      rw [hxy]
      group
    · change c⁻¹ * σ.multiplier a * c = σ.multiplier a
      exact inv_mul_cancel_comm c (σ.multiplier a)

/-- In a commutative centralizer the Gram congruence is multiplication by a
scalar times an involution norm. -/
theorem isConj_conjugateByWithGram_iff_mul_norm (a : σ.similitudes) {x y : Aˣ}
    (hC : ∀ b c : Aˣ, Commute b (σ.underlyingUnit a) →
      Commute c (σ.underlyingUnit a) → Commute b c)
    (hx : Commute (σ.leftGram x) (σ.underlyingUnit a))
    (hy : Commute (σ.leftGram y) (σ.underlyingUnit a)) :
    IsConj (σ.conjugateByWithGram a x hx) (σ.conjugateByWithGram a y hy) ↔
      ∃ (c : kˣ) (b : Aˣ), Commute b (σ.underlyingUnit a) ∧
        σ.leftGram y = scalarUnits c * (σ.leftGram x * σ.leftGram b) := by
  rw [isConj_conjugateByWithGram_iff]
  constructor <;> rintro ⟨c, b, hb, h⟩ <;> refine ⟨c, b, hb, ?_⟩
  · rw [h, (hC _ _ hb hx).eq]
    simp only [mul_assoc, leftGram]
  · rw [(hC _ _ hb hx).eq, mul_assoc, ← leftGram]
    exact h

section ScalarExtension

variable (R : Type) [CommRing R] [Algebra k R]

theorem leftGram_extendUnit (x : Aˣ) :
    (σ.baseChange R).leftGram (extendUnit (F := k) R x) =
      extendUnit (F := k) R (σ.leftGram x) := by
  apply Units.ext
  change ((1 : R) ⊗ₜ[k] (x : A)) * (σ.baseChange R) ((1 : R) ⊗ₜ[k] (x : A)) =
    (1 : R) ⊗ₜ[k] ((x : A) * σ (x : A))
  rw [baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The similitude constructed from a Gram parameter commutes with change
from the ground ring to a coefficient algebra. -/
theorem diagonalPoints_conjugateByWithGram (a : σ.similitudes) (x : Aˣ)
    (h : Commute (σ.leftGram x) (σ.underlyingUnit a)) :
    σ.diagonalPoints R (σ.conjugateByWithGram a x h) =
      (σ.baseChange R).conjugateByWithGram (σ.diagonalPoints R a) (extendUnit (F := k) R x)
        (by
          change Commute ((σ.baseChange R).leftGram (extendUnit (F := k) R x))
            (extendUnit (F := k) R (σ.underlyingUnit a))
          rw [leftGram_extendUnit]
          exact h.map (Units.map (Algebra.TensorProduct.includeRight :
            A →ₐ[k] R ⊗[k] A).toMonoidHom)) := by
  apply Subtype.ext
  apply Prod.ext
  · change extendUnit (F := k) R (x⁻¹ * σ.underlyingUnit a * x) =
      (extendUnit (F := k) R x)⁻¹ * extendUnit (F := k) R (σ.underlyingUnit a) *
        extendUnit (F := k) R x
    simp only [extendUnit, _root_.map_mul, _root_.map_inv]
  · rfl

end ScalarExtension

end Langlands.Shimura.AlgebraInvolution
