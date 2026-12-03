import Langlands.Shimura.Unitary.Similitude
import Mathlib.Tactic.Group

/-! # Similitude coordinates on frames of a twisted regular form -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (σ : AlgebraInvolution R A) (s : Aˣ)

/-- A frame carries the twist by `s` to the reference regular form up to
an invertible scalar. Multipliers are retained in the actual similitude group. -/
abbrev RegularFormFrame := {f : Aˣ // ∃ c : Rˣ, f * s * σ.units f = scalarUnits c}

namespace RegularFormFrame

variable {σ s}

private def multiplier (f : RegularFormFrame σ s) : Rˣ := f.property.choose

private theorem equation (f : RegularFormFrame σ s) :
    f.val * s * σ.units f.val = scalarUnits f.multiplier := f.property.choose_spec

private theorem inverse_equation (f : RegularFormFrame σ s) :
    f.val⁻¹ * σ.units f.val⁻¹ = s * (scalarUnits f.multiplier)⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  rw [σ.units_inv]
  calc
    _ = f.val⁻¹ * (σ.units f.val)⁻¹ * scalarUnits f.multiplier := rfl
    _ = f.val⁻¹ * scalarUnits f.multiplier * (σ.units f.val)⁻¹ := by
      rw [mul_assoc, (scalarUnits_commute f.multiplier (σ.units f.val)⁻¹).eq.symm, ← mul_assoc]
    _ = s := by rw [← f.equation]; group

/-- The coordinate of a frame relative to the reference frame `f₀`. Its
underlying unit is `f₀ * f⁻¹`. -/
def toSimilitude (f₀ f : RegularFormFrame σ s) : σ.similitudes :=
  ⟨(f₀.val * f.val⁻¹, f₀.multiplier * f.multiplier⁻¹), by
    rw [σ.mem_similitudes_iff_units]
    change (f₀.val * f.val⁻¹) * σ.units (f₀.val * f.val⁻¹) =
      scalarUnits (f₀.multiplier * f.multiplier⁻¹)
    rw [σ.units_mul]
    calc
      _ = f₀.val * (f.val⁻¹ * σ.units f.val⁻¹) * σ.units f₀.val := by simp only [mul_assoc]
      _ = (f₀.val * s * σ.units f₀.val) * (scalarUnits f.multiplier)⁻¹ := by
        rw [f.inverse_equation, ← _root_.map_inv (scalarUnits (A := A))]
        simp only [mul_assoc, (scalarUnits_commute f.multiplier⁻¹ (σ.units f₀.val)).eq]
      _ = _ := by rw [f₀.equation, _root_.map_mul, _root_.map_inv]⟩

@[simp] theorem toSimilitude_underlying (f₀ f : RegularFormFrame σ s) :
    σ.underlyingUnit (toSimilitude f₀ f) = f₀.val * f.val⁻¹ := rfl

/-- The frame with specified similitude coordinate. -/
def ofSimilitude (f₀ : RegularFormFrame σ s) (a : σ.similitudes) : RegularFormFrame σ s :=
  ⟨(σ.underlyingUnit a)⁻¹ * f₀.val, f₀.multiplier * (σ.multiplier a)⁻¹, by
    let b := σ.underlyingUnit a⁻¹
    have hb : b * σ.units b = scalarUnits (σ.multiplier a⁻¹) :=
      (σ.mem_similitudes_iff_units _).mp a⁻¹.property
    change (b * f₀.val) * s * σ.units (b * f₀.val) = _
    rw [σ.units_mul]
    calc
      _ = b * (f₀.val * s * σ.units f₀.val) * σ.units b := by simp only [mul_assoc]
      _ = scalarUnits f₀.multiplier * (b * σ.units b) := by
        rw [f₀.equation, (scalarUnits_commute f₀.multiplier b).eq.symm]
        simp only [mul_assoc]
      _ = _ := by rw [hb, _root_.map_inv, _root_.map_mul]⟩

@[simp] theorem ofSimilitude_val (f₀ : RegularFormFrame σ s) (a : σ.similitudes) :
    (ofSimilitude f₀ a).val = (σ.underlyingUnit a)⁻¹ * f₀.val := rfl

/-- Choosing one frame identifies the space of frames with the actual
similitude group. The scalar embedding ensures uniqueness of the multiplier. -/
def similitudeEquiv (hR : Function.Injective (algebraMap R A)) (f₀ : RegularFormFrame σ s) :
    RegularFormFrame σ s ≃ σ.similitudes where
  toFun := toSimilitude f₀
  invFun := ofSimilitude f₀
  left_inv f := by
    apply Subtype.ext
    rw [ofSimilitude_val, toSimilitude_underlying]
    group
  right_inv a := by
    apply σ.underlyingUnit_injective hR
    rw [toSimilitude_underlying, ofSimilitude_val]
    group

/-- A commuting reference frame lets rational changes of basis and level
changes act on the two sides of the actual group coordinate. -/
theorem toSimilitude_eq_of_frame_eq (hR : Function.Injective (algebraMap R A))
    (f₀ f f' : RegularFormFrame σ s) (a b : σ.similitudes)
    (ha : Commute f₀.val (σ.underlyingUnit a))
    (hf : f'.val = σ.underlyingUnit b * f.val * (σ.underlyingUnit a)⁻¹) :
    toSimilitude f₀ f' = a * toSimilitude f₀ f * b⁻¹ := by
  apply σ.underlyingUnit_injective hR
  simp only [toSimilitude_underlying, hf, _root_.map_mul, _root_.map_inv, mul_inv_rev, inv_inv,
    ← mul_assoc, ha.eq]

end RegularFormFrame
end Langlands.Shimura.AlgebraInvolution
