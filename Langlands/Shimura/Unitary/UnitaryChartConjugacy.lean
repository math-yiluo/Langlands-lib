import Langlands.Shimura.Unitary.UnitaryChartConjugacyStatement
import Langlands.Shimura.Unitary.UnitaryChartDatum

/-! # Descent of regular conjugacy to the linear chart group -/

open NumberField
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open KottwitzLocal KottwitzUnramified

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  {gamma : UnitaryPoints p D} (hreg : IsUnitaryRegularSemisimple c gamma)

include hreg

private theorem chartConjugacy_iff_of_regular (y : LinearPoints K n p) :
    (∃ g : (PadicAlgCl p ⊗[ℚ] A)ˣ,
      g⁻¹ * geometricUnit A p (linearUnit c y) * g = geometricUnit A p (unitaryUnit p D gamma)) ↔
    ∃ h : LinearPoints K n p, MulAut.conj h (chartUnit c gamma) = y := by
  constructor
  · intro hgeo
    simpa only [MulAut.conj_apply] using exists_chart_conjugator c hreg hgeo
  · rintro ⟨h, hh⟩
    let f := (geometricUnit A p).comp (linearUnit c)
    have he : h⁻¹ * y * h = chartUnit c gamma := by
      rw [← hh, MulAut.conj_apply]
      group
    refine ⟨f h, ?_⟩
    simpa only [f, map_mul, map_inv, MonoidHom.comp_apply, linearUnit_chartUnit] using
      congrArg f he

/-- Stable conjugacy of regular unitary chart points is conjugacy in the linear group. -/
theorem isUnitaryStablyConjugate_iff_chartConjugate (x : UnitaryPoints p D) :
    IsUnitaryStablyConjugate gamma x ↔
      ∃ h : LinearPoints K n p, MulAut.conj h (chartUnit c gamma) = chartUnit c x := by
  simpa only [linearUnit_chartUnit, IsUnitaryStablyConjugate] using
    chartConjugacy_iff_of_regular c hreg (chartUnit c x)

/-- The regular norm condition is conjugacy of the twisted norm in the linear group. -/
theorem isUnitaryNormOf_iff_chartConjugate (delta : LinearPoints K n p) :
    IsUnitaryNormOf c gamma delta ↔
      ∃ h : LinearPoints K n p, MulAut.conj h (chartUnit c gamma) = twistedNorm c delta :=
  chartConjugacy_iff_of_regular c hreg (twistedNorm c delta)

omit hreg in
/-- Both regular conjugacy comparisons for a unitary chart. -/
theorem unitaryChartConjugacy : UnitaryChartConjugacy := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D p _ c gamma hreg
  exact ⟨isUnitaryStablyConjugate_iff_chartConjugate c hreg,
    isUnitaryNormOf_iff_chartConjugate c hreg⟩

variable (hp : IsUnramifiedAt (rationalPrimePlace p) K)

/-- Stable conjugacy is conjugacy of the unitary images in the local datum's linear group. -/
theorem isUnitaryStablyConjugate_iff_datumConjugate (x : UnitaryPoints p D) :
    IsUnitaryStablyConjugate gamma x ↔
      ∃ h : (chartUnitaryDatum c hp).H,
        MulAut.conj h (chartDatumUnitaryEquiv c hp gamma).val = (chartDatumUnitaryEquiv c hp x).val :=
  isUnitaryStablyConjugate_iff_chartConjugate c hreg x

/-- Norm matching is conjugacy of the norm in the local datum's linear group. -/
theorem isUnitaryNormOf_iff_datumConjugate (delta : LinearPoints K n p) :
    IsUnitaryNormOf c gamma delta ↔
      ∃ h : (chartUnitaryDatum c hp).H,
        MulAut.conj h (chartDatumUnitaryEquiv c hp gamma).val =
          (chartUnitaryDatum c hp).norm ((chartDatumLinearEquiv c hp).symm delta) := by
  have hnorm : (chartUnitaryDatum c hp).norm ((chartDatumLinearEquiv c hp).symm delta) =
      twistedNorm c delta := chartDatumLinearEquiv_norm c hp delta
  rw [hnorm]
  exact isUnitaryNormOf_iff_chartConjugate c hreg delta

end Langlands.Shimura.UnitaryFundamentalLemma
