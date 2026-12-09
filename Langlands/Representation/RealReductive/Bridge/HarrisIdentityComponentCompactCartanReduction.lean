import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentDescentStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCompactCartanCharacterStatement

/-!
# The compact Cartan formula on the identity component gives the Harris formula

`DiscreteSeriesCompactCartanCharacterStatement`, applied to the identity component
`R° = (harrisSimilitude D C).identityComponent`, together with the three descent statements of
`HarrisIdentityComponentDescentStatement D C`, implies
`HarrisMultiplierOneCompactCartanCharacterStatement D C`.

The proof first derives `HarrisMultiplierOneCompactCartanCharacterExistenceStatement D C`
(theorem `harrisMultiplierOneCompactCartanCharacterExistence_of_descent`) and then applies
`harrisMultiplierOneCompactCartanCharacterReduction`.
-/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => (E →+* ℝ)

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩
private local instance [Module.Finite ℚ A] :
    MeasurableSpace (harrisSimilitude D C).identityComponent.zeroGroup := borel _
private local instance [Module.Finite ℚ A] :
    BorelSpace (harrisSimilitude D C).identityComponent.zeroGroup := ⟨rfl⟩

/-- The compact Cartan character formula `DiscreteSeriesCompactCartanCharacterStatement` for the
identity component `R°` of the Harris similitude group, together with
`HarrisIdentityComponentDescentStatement D C`, implies the compact Cartan character formula on
the multiplier-one Harris group. -/
def HarrisIdentityComponentCompactCartanReductionStatement : Prop :=
  (letI : Module.Finite ℚ A := D.finite_rat;
    DiscreteSeriesCompactCartanCharacterStatement.{w, w, h}
      (harrisSimilitude D C).identityComponent) →
    HarrisIdentityComponentDescentStatement.{u,v,w,h} D C →
      HarrisMultiplierOneCompactCartanCharacterStatement.{u,v,w,h} D C

set_option maxHeartbeats 2000000 in
/-- The compact Cartan formula `DiscreteSeriesCompactCartanCharacterStatement` for `R°` and the
descent statements give the existence form
`HarrisMultiplierOneCompactCartanCharacterExistenceStatement D C`. -/
theorem harrisMultiplierOneCompactCartanCharacterExistence_of_descent
    (h13 : letI : Module.Finite ℚ A := D.finite_rat
      DiscreteSeriesCompactCartanCharacterStatement.{w, w, h}
        (harrisSimilitude D C).identityComponent)
    (hD : HarrisIdentityComponentDescentStatement.{u,v,w,h} D C) :
    HarrisMultiplierOneCompactCartanCharacterExistenceStatement.{u,v,w,h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  let : Fintype (E →+* ℝ) := Fintype.ofFinite I
  obtain ⟨h1, ⟨hcc, h2⟩, h3⟩ := hD
  intro χ μ hμ P hP hχ S hK hL hirr R₀
  obtain ⟨hπirr, hπds, η, hη, hηa, hΘ⟩ := h1 χ μ hμ P hP hχ S hK hL hirr
  have hμ₀ := isHaarMeasure_harrisIdentityComponentZeroMeasure D C μ
  obtain ⟨lam, μ₀', Θ, -, hpar, hreg, hform, ρ, dπ, χ', hHC, hinf, hz⟩ :=
    h13 (isInnerType_harrisIdentityComponent D C)
      (connectedSpace_harrisIdentityComponent_zeroGroup D C)
      (harrisIdentityComponentZeroMeasure D C μ) hμ₀ (harrisIdentityComponentTorus D C) hcc
      (harrisIdentityComponentRepresentation P hP.1 hχ S hK hL) η hπirr hπds hη hηa
  obtain ⟨lamH, hrel, hinj, hint, hformH⟩ := h2 lam hpar.2.1 hpar.2.2.1
  exact ⟨lamH, hinj, hint, h3 P hP.1 χ⁻¹ hχ S hK hL lam lamH hrel ρ dπ χ' hHC hinf hz,
    fun g => Θ ((harrisIdentityComponentZeroGroupEquiv D C).symm g), hΘ Θ hreg,
    fun g d hd hg => hformH Θ hform g d hd hg⟩

/-- `HarrisIdentityComponentCompactCartanReductionStatement` holds: the formula on `R°` and the
descent statements give `HarrisMultiplierOneCompactCartanCharacterStatement D C`. -/
theorem harrisIdentityComponentCompactCartanReduction :
    HarrisIdentityComponentCompactCartanReductionStatement.{u,v,w,h} D C := fun h13 hD =>
  harrisMultiplierOneCompactCartanCharacterReduction D C
    (harrisMultiplierOneCompactCartanCharacterExistence_of_descent D C h13 hD)

end Langlands.RealReductive.Bridge
