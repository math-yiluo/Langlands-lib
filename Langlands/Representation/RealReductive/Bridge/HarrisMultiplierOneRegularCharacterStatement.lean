import Langlands.Shimura.PEL.HarrisEllipticWeylDenominator
import Langlands.Shimura.PEL.HarrisRankTwoCharacterRestriction
import Langlands.Shimura.PEL.HarrisUnitaryShiftedParameter

/-! # Harish-Chandra's regularity theorem on the multiplier-one Harris group

Harish-Chandra's regularity theorem for the characters of irreducible unitary
representations (Knapp 1986, Theorem 10.36, p. 372), specialized to the irreducible
summands of the restriction of a Harris real representation to the multiplier-one subgroup
`H = ker ν` of the real points of the similitude group: the character of the summand action
`harrisSummandAction` is represented by a function on `H` that is continuous on the regular
elements, in the sense of `IsMultiplierOneRegularCharacter`. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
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

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "H" => ↥(multiplier σ).ker

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩

/-- Harish-Chandra's regularity theorem for an irreducible summand of the restriction to the
multiplier-one group `H` of a Harris real representation.

Let `P` be unitary on the norm-one group `G₁`, with central character `χ⁻¹`, and let `S` be
an irreducible `(𝔤, K)`-submodule of its compact-finite vectors, on whose Hilbert closure
`H` acts by `harrisSummandAction`. Then this action has a regular character function: a
function `Ψ : H → ℂ`, continuous on the regular elements of `H`, such that for every test
function on `G₁` with central character `χ` supported in `H`, the product with `Ψ` is
integrable for the Haar measure `μ.comap` on `H` and its integral is the trace of the
integrated operator. -/
def HarrisMultiplierOneRegularCharacterStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), μ.IsHaarMeasure →
    ∀ (P : RealRepresentation.{u,v,w,h} D C) (hU : P.IsUnitaryOnNormOne)
      (hχ : HasCentralCharacter σ P.linearAction χ⁻¹)
      (S : Submodule ℂ P.finitePart.toSubmodule)
      (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S),
      IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
        (restrictLieAction P.lie S hL) →
        let R₀ := harrisSummandAction P hU hχ S hK hL
        letI : CompleteSpace (harrisSummandClosure P S) :=
          (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
        ∃ Ψ : H → ℂ, IsMultiplierOneRegularCharacter D C (fun g => R₀ g) μ χ Ψ

end Langlands.RealReductive.Bridge
