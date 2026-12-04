import Langlands.Shimura.Unitary.CMData
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Algebra.CentralSimple.NumberFieldLandherr
import Mathlib.Tactic.Group

/-! # Gram parameters for ordinary unitary conjugacy -/

noncomputable section

set_option autoImplicit false

open Langlands.TraceFormula

namespace Langlands.Shimura.AlgebraInvolution

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (σ : AlgebraInvolution k A)

/-- The symmetric unit formed by a unit and its adjoint, in that order. -/
def leftGram (x : Aˣ) : Aˣ := x * σ.units x

@[simp] theorem units_leftGram (x : Aˣ) : σ.units (σ.leftGram x) = σ.leftGram x := by
  simp only [leftGram, units_mul, units_units]

theorem leftGram_mul (x y : Aˣ) :
    σ.leftGram (x * y) = x * σ.leftGram y * σ.units x := by
  simp only [leftGram, units_mul, mul_assoc]

theorem leftGram_eq_one_iff (x : Aˣ) : σ.leftGram x = 1 ↔ x ∈ σ.unitary := by
  rw [σ.mem_unitary_iff, Units.ext_iff]
  rfl

/-- Two conjugators have the same Gram value precisely when their ratio on the right is
unitary. -/
theorem leftGram_eq_leftGram_iff (x y : Aˣ) :
    σ.leftGram y = σ.leftGram x ↔ x⁻¹ * y ∈ σ.unitary := by
  have h : σ.leftGram y = x * σ.leftGram (x⁻¹ * y) * σ.units x := by
    rw [← σ.leftGram_mul, mul_inv_cancel_left]
  rw [← σ.leftGram_eq_one_iff]
  constructor
  · intro hxy
    have he : x * σ.leftGram (x⁻¹ * y) * σ.units x = x * 1 * σ.units x := by
      rw [← h, hxy, mul_one]; rfl
    exact mul_left_cancel (mul_right_cancel he)
  · intro hu
    rw [h, hu, mul_one]; rfl

/-- The conjugate of a unitary element by an ambient unit is unitary exactly when the
conjugator's Gram value centralizes that element. -/
theorem conj_mem_unitary_iff_leftGram_commute {a : Aˣ} (ha : a ∈ σ.unitary) (x : Aˣ) :
    x⁻¹ * a * x ∈ σ.unitary ↔ Commute (σ.leftGram x) a := by
  let θ := σ.inverseUnits
  have haf : a = θ a := ha
  have hθ : σ.units x = (θ x)⁻¹ := by
    change σ.units x = (σ.units x⁻¹)⁻¹
    rw [units_inv, inv_inv]
  change (x⁻¹ * a * x = θ (x⁻¹ * a * x)) ↔ Commute (x * σ.units x) a
  rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, ← haf, hθ]
  constructor
  · intro h
    show (x * (θ x)⁻¹) * a = a * (x * (θ x)⁻¹)
    calc
      (x * (θ x)⁻¹) * a = x * ((θ x)⁻¹ * a * θ x) * (θ x)⁻¹ := by group
      _ = x * (x⁻¹ * a * x) * (θ x)⁻¹ :=
        congrArg (fun z : Aˣ => x * z * (θ x)⁻¹) h.symm
      _ = a * (x * (θ x)⁻¹) := by group
  · intro h
    calc
      x⁻¹ * a * x = x⁻¹ * (a * (x * (θ x)⁻¹)) * θ x := by group
      _ = x⁻¹ * ((x * (θ x)⁻¹) * a) * θ x :=
        congrArg (fun z : Aˣ => x⁻¹ * z * θ x) h.eq.symm
      _ = (θ x)⁻¹ * a * θ x := by group

private theorem ambientConjugate_eq_iff_commute (a x y : Aˣ) :
    x⁻¹ * a * x = y⁻¹ * a * y ↔ Commute (y * x⁻¹) a := by
  constructor
  · intro h
    show (y * x⁻¹) * a = a * (y * x⁻¹)
    calc
      (y * x⁻¹) * a = y * (x⁻¹ * a * x) * x⁻¹ := by group
      _ = y * (y⁻¹ * a * y) * x⁻¹ := congrArg (fun z : Aˣ => y * z * x⁻¹) h
      _ = a * (y * x⁻¹) := by group
  · intro h
    calc
      x⁻¹ * a * x = y⁻¹ * ((y * x⁻¹) * a) * x := by group
      _ = y⁻¹ * (a * (y * x⁻¹)) * x := congrArg (fun z : Aˣ => y⁻¹ * z * x) h.eq
      _ = y⁻¹ * a * y := by group

/-- Within one ambient conjugacy class, unitary conjugacy is congruence of the Gram
parameters by units of the ambient centralizer. -/
theorem unitaryConjugate_iff_leftGram_congr (a x y : Aˣ) :
    IsTwistedConjugate σ.unitary (MonoidHom.id Aˣ) (x⁻¹ * a * x) (y⁻¹ * a * y) ↔
      ∃ c : Aˣ, Commute c a ∧ σ.leftGram y = c * σ.leftGram x * σ.units c := by
  constructor
  · rintro ⟨u, hu, h⟩
    let c := y * (x * u)⁻¹
    have hxu : (x * u)⁻¹ * a * (x * u) = y⁻¹ * a * y := by
      calc
        (x * u)⁻¹ * a * (x * u) = u⁻¹ * (x⁻¹ * a * x) * u := by group
        _ = y⁻¹ * a * y := h
    refine ⟨c, (ambientConjugate_eq_iff_commute a (x * u) y).mp hxu, ?_⟩
    have hy : c * (x * u) = y := by simp only [c, inv_mul_cancel_right]
    calc
      σ.leftGram y = σ.leftGram (c * (x * u)) := congrArg σ.leftGram hy.symm
      _ = c * σ.leftGram x * σ.units c := by
        rw [σ.leftGram_mul, σ.leftGram_mul x u, (σ.leftGram_eq_one_iff u).mpr hu, mul_one]; rfl
  · rintro ⟨c, hc, h⟩
    let u := (c * x)⁻¹ * y
    have hu : u ∈ σ.unitary :=
      (σ.leftGram_eq_leftGram_iff (c * x) y).mp (h.trans (σ.leftGram_mul c x).symm)
    refine ⟨u, hu, ?_⟩
    have hy : y = c * (x * u) := by dsimp [u]; group
    have hcu : Commute ((c * (x * u)) * (x * u)⁻¹) a := by
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using hc
    change u⁻¹ * (x⁻¹ * a * x) * u = y⁻¹ * a * y
    calc
      u⁻¹ * (x⁻¹ * a * x) * u = (x * u)⁻¹ * a * (x * u) := by group
      _ = (c * (x * u))⁻¹ * a * (c * (x * u)) :=
        (ambientConjugate_eq_iff_commute a (x * u) (c * (x * u))).mpr hcu
      _ = y⁻¹ * a * y := by rw [← hy]

/-- In the commutative centralizer of a regular element, the congruence relation is
multiplication of the Gram parameter by the involution norm `c * σ(c)`. -/
theorem unitaryConjugate_iff_leftGram_mul_norm {a : Aˣ} (ha : a ∈ σ.unitary)
    (hC : ∀ b c : Aˣ, Commute b a → Commute c a → Commute b c)
    {x : Aˣ} (hx : x⁻¹ * a * x ∈ σ.unitary) (y : Aˣ) :
    IsTwistedConjugate σ.unitary (MonoidHom.id Aˣ) (x⁻¹ * a * x) (y⁻¹ * a * y) ↔
      ∃ c : Aˣ, Commute c a ∧ σ.leftGram y = σ.leftGram x * σ.leftGram c := by
  have hxa := (σ.conj_mem_unitary_iff_leftGram_commute ha x).mp hx
  rw [σ.unitaryConjugate_iff_leftGram_congr]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, by rw [h, (hC c (σ.leftGram x) hc hxa).eq, mul_assoc]; rfl⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, by rw [(hC c (σ.leftGram x) hc hxa).eq, mul_assoc]; exact h⟩

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField Langlands.GroupScheme Quaternionic
open scoped TensorProduct

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

/-- A symmetric unit that is a Gram value over every completion is a rational Gram value. -/
theorem exists_leftGram_eq_of_local (b : Aˣ) (hb : D.involution.units b = b)
    (hlocal : ∀ v : Langlands.Global.Place E,
      ∃ x : (Langlands.Global.placeCompletion E v ⊗[E] A)ˣ,
        ((D.involution.baseChange (Langlands.Global.placeCompletion E v)).leftGram x :
          Langlands.Global.placeCompletion E v ⊗[E] A) =
          (1 : Langlands.Global.placeCompletion E v) ⊗ₜ[E] (b : A)) :
    ∃ x : Aˣ, D.involution.leftGram x = b := by
  let : FiniteDimensional F A := D.finite
  let : Algebra.IsCentral F A := D.central
  let : IsSimpleRing A := D.simple
  let τ : FirstKindInvolution E A :=
    { toLinearMap := D.involution.linear
      map_one' := D.involution.map_one
      map_mul' := D.involution.map_mul
      involutive' := D.involution.involutive }
  have hτ (x : F) : τ (algebraMap F A x) = algebraMap F A (SU3Root.conjugation E F x) := by
    change D.involution (algebraMap F A x) = _
    rw [D.onCenter, SU3Root.conjugation_unique E F _ (cmConjugation_ne_one E F)]
  have hl (v : Langlands.Global.Place E) :
      ∃ x : (Langlands.Global.placeCompletion E v ⊗[E] A)ˣ,
        (1 : Langlands.Global.placeCompletion E v) ⊗ₜ[E] (b : A) =
          (x : Langlands.Global.placeCompletion E v ⊗[E] A) *
            τ.baseChange (Langlands.Global.placeCompletion E v) x := by
    obtain ⟨x, hx⟩ := hlocal v
    exact ⟨x, hx.symm⟩
  obtain ⟨x, hx⟩ := Langlands.CentralSimple.numberFieldLandherr E F A τ hτ b
    (congrArg Units.val hb) hl
  exact ⟨x, Units.ext hx.symm⟩

end Langlands.Shimura.CentralSimpleUnitaryData
