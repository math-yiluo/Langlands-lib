import Langlands.Endoscopy.Weighted.InversionUnit

/-! # Orbital integrals of the unit for inversion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Inversion
open MeasureTheory QuotientIntegration

universe u
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def integrand (δ : Fˣ) : LeftQuotient (⊥ : Subgroup Fˣ) → ℂ :=
  twistedIntegrand (twist F) δ ⊥ bot_le 1 (fun _ => rfl) ((unit F).test (twist F))
    (fun _ => twistedWeight (∅ : Finset ℝ) ⊥ (fun _ => 0)) (fun _ _ => rfl)

def supportedClass : Classes F → ℂ :=
  ((unitClass F).range : Set (Classes F)).indicator (fun _ => 1)

theorem pullback (D : Representatives F) (r : Classes F) :
    (fun x => integrand F (D.δ r) (Quotient.mk _ x)) =
      (K F : Set Fˣ).indicator (fun _ => supportedClass F r) := by
  funext x
  change (unit F).test (twist F) ((twist F).conj x (D.δ r)) * (1 : ℂ) *
    twistedWeight (∅ : Finset ℝ) ⊥ (fun _ => 0) = _
  rw [unit_test, weight, mul_one, mul_one]
  by_cases hr : r ∈ (unitClass F).range <;> by_cases hx : x ∈ K F <;>
    simp [supportedClass, Set.indicator, D.support_iff, hr, hx, -MonoidHom.coe_range]

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]
  [MeasurableSpace (LeftQuotient (⊥ : Subgroup Fˣ))]
  [BorelSpace (LeftQuotient (⊥ : Subgroup Fˣ))]

def orbital (δ : Fˣ) : ℂ :=
  twistedUnitIntegral (twist F) F (LinearEquiv.neg F : F ≃ₗ[F] F) (unit F) δ ⊥ bot_le
    (trivialQuotientMeasure (dg F)) 1 (fun _ => rfl) (∅ : Finset ℝ) ⊥ (fun _ _ => 0)
    (fun _ _ => rfl)

theorem integrable (D : Representatives F) (r : Classes F) :
    Integrable (integrand F (D.δ r)) (trivialQuotientMeasure (dg F)) := by
  apply (integrable_map_equiv trivialQuotientHomeomorph.symm.toMeasurableEquiv
    (integrand F (D.δ r))).mpr
  change Integrable (fun x => integrand F (D.δ r) (Quotient.mk _ x)) (dg F)
  rw [pullback, integrable_indicator_iff (open_K F).measurableSet]
  exact integrableOn_const (by rw [mass]; simp)

theorem orbital_eq [CharZero F] (hp : 2 < ringChar (LocalField.ResidueField F))
    (D : Representatives F) (r : Classes F) :
    orbital F (D.δ r) = supportedClass F r := by
  rw [orbital, twistedUnitIntegral, factor F hp, integral_trivialQuotientMeasure]
  change (↑(1 : ℝ) : ℂ) * (∫ x, integrand F (D.δ r) (Quotient.mk _ x) ∂dg F) = _
  rw [pullback, integral_indicator (open_K F).measurableSet, setIntegral_const,
    Measure.real, mass]
  simp

end Langlands.Endoscopy.Weighted.Inversion
