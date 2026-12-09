import Langlands.Shimura.Unitary.PadicUnitaryChartCoset
import Langlands.Shimura.Unitary.UnitaryChartIwasawa
import Langlands.Shimura.Unitary.HarrisNormOneCompactQuotient
import Langlands.Global.LocalModularCharacterAdjointDeterminantStatement
import Langlands.TraceFormula.UnitTwistedOrbitalCoset

/-!
# The unit orbital integral on the local unitary group at an unramified prime

Let `c` be an unramified chart of a central simple unitary datum at a rational prime `p`
unramified in `K`, and `y ∈ G₀(ℚ_p)` whose matrix coordinates are integral regular at every
place above `p`. Then `y ∈ unitaryLevel c`, and the orbital integral at `y` of the indicator of
`unitaryLevel c` is `μ_G(unitaryLevel c) / μ_C(C ∩ unitaryLevel c)`, `C` the centralizer of `y`,
for any compatible choice of Haar measures (`orbitalIntegral_unitaryLevel_of_isIntegralRegular`).
See `UnitaryLevelUnitOrbital.md`.
-/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.PadicCharts

open Langlands.Global Langlands.GroupScheme Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.TraceFormula Langlands.QuotientIntegration

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E K A : Type} [Field E] [NumberField E]
  [IsTotallyReal E] [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  (D : CentralSimpleUnitaryData E K A n)
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- A point of `G₀(ℚ_p)` whose matrix coordinates are integral regular lies in
`unitaryLevel c`. -/
theorem mem_unitaryLevel_of_isIntegralRegular
    {y : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))}
    (hy : IsIntegralRegular
      (pointUnit c.charts (D.unitaryLocalInclusion (rationalPrimePlace p) y))) :
    y ∈ unitaryLevel c := by
  rw [mem_unitaryLevel_iff D c, integralUnitaryUnits, Subgroup.mem_comap, Subgroup.coe_subtype,
    mem_integralMatrixUnits, unitaryChartEquiv_val]
  refine ⟨fun w i j => ?_, fun w i j => ?_⟩
  · obtain ⟨h, -⟩ := hy w
    exact h.1 i j
  · obtain ⟨h, -⟩ := hy w
    exact h.2 i j

/-- The mass `μ_G(unitaryLevel c) / μ_C(C ∩ unitaryLevel c)` of the unit orbital integral at
`y ∈ G₀(ℚ_p)`, where `C` is the centralizer of `y` and `C ∩ unitaryLevel c` is the preimage of
`unitaryLevel c` in `C`. -/
def unitaryLevelUnitMass
    {y : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))}
    [MeasurableSpace (twistedCentralizer (MonoidHom.id _) y)]
    (μG : Measure (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))))
    (μC : Measure (twistedCentralizer (MonoidHom.id _) y)) : ℝ≥0∞ :=
  μG (unitaryLevel c : Set _) / μC (Subtype.val ⁻¹' (unitaryLevel c : Set _))

omit [IsScalarTower E K A] in
/-- For Haar measures the unit mass is positive and finite: `unitaryLevel c` is compact and
open in `G₀(ℚ_p)`, and its preimage is compact and open in the closed subgroup `C`. -/
theorem unitaryLevelUnitMass_pos_lt_top
    {y : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))}
    [MeasurableSpace (twistedCentralizer (MonoidHom.id _) y)]
    [BorelSpace (twistedCentralizer (MonoidHom.id _) y)]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) y))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) y))]
    (μG : Measure (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))))
    [IsHaarMeasure μG]
    (μC : Measure (twistedCentralizer (MonoidHom.id _) y)) [IsHaarMeasure μC] [μC.Regular]
    [IsMulRightInvariant μC] :
    0 < unitaryLevelUnitMass D c μG μC ∧ unitaryLevelUnitMass D c μG μC < ⊤ :=
  unitMass_pos_lt_top (MonoidHom.id _) continuous_id y
    ⟨unitaryLevel c, unitaryLevel_isOpen c⟩ (unitaryLevel_isCompact c) μG μC

/-- **The unit orbital integral at an unramified prime.** Let `K` be unramified at `p` and
`y ∈ G₀(ℚ_p)` with integral regular matrix coordinates in the unramified chart `c`. For Haar
measures `μ_G` on `G₀(ℚ_p)` and `μ_C` on the centralizer `C` of `y`, and a compatible measure
`ν` on `C \ G₀(ℚ_p)`, the orbital integral at `y` of the indicator of `unitaryLevel c` is
`unitaryLevelUnitMass D c μG μC = μ_G(unitaryLevel c) / μ_C(C ∩ unitaryLevel c)`. -/
theorem orbitalIntegral_unitaryLevel_of_isIntegralRegular
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    {y : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))}
    (hy : IsIntegralRegular
      (pointUnit c.charts (D.unitaryLocalInclusion (rationalPrimePlace p) y)))
    [MeasurableSpace (twistedCentralizer (MonoidHom.id _) y)]
    [BorelSpace (twistedCentralizer (MonoidHom.id _) y)]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) y))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) y))]
    (μG : Measure (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))))
    [IsHaarMeasure μG]
    (μC : Measure (twistedCentralizer (MonoidHom.id _) y)) [IsHaarMeasure μC] [μC.Regular]
    [IsMulRightInvariant μC]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) y)))
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id _) y) μG μC ν) :
    orbitalIntegral y ν ((unitaryLevel c : Set _).indicator fun _ => (1 : ℂ)) =
      (((unitaryLevelUnitMass D c μG μC).toReal : ℝ) : ℂ) :=
  twistedOrbitalIntegral_unit_of_coset (MonoidHom.id _) continuous_id y
    ⟨unitaryLevel c, unitaryLevel_isOpen c⟩ (unitaryLevel_isCompact c) (fun _ hk => hk)
    (mem_unitaryLevel_of_isIntegralRegular D c hy) μG μC ν hν
    (isTwistedCosetCondition_unitaryLevel D c hunr hy)

end Langlands.Shimura.KottwitzUnramified.PadicCharts
