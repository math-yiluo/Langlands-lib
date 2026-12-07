import Langlands.Shimura.PEL.HarrisPacketCohomologyReduction
import Langlands.Shimura.PEL.HarrisPacketSummandUnitaryCohomology
import Langlands.Representation.Archimedean.Kostant.ProductGradingHighestWeight

/-! # The lowest compact type of a Harris discrete-series summand

The specialization of Borel–Wallach II.5.2 to an irreducible summand of a member of the
Harris discrete-series packet, phrased with the matrix unitary pair
`harrisUnitaryStabilizerPair` and its inclusion `harrisPacketUnitaryPairInclusion`. -/

noncomputable section

open Algebra NumberField Module MeasureTheory MeasureTheory.Measure
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The matrix unit `E_ab` at the place `i`, as an element of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`. -/
def harrisRootVector {n : ℕ} {I : Type*} [DecidableEq I] (i : I) (a b : Fin n) :
    HarrisUnitaryLieAlgebra n I :=
  HarrisUnitaryLieAlgebra.mk (Pi.single i (Matrix.single a b 1))

/-- The sum, at the place `i` and in the standard weight coordinates, of the roots
`e_a - e_b` that are positive on the diagonal grading `c` (that is, `c i b < c i a`) and
whose root vector `E_ab` at `i` lies outside the compact Lie algebra
`harrisUnitaryCompactLie n I d`. For a grading `c` that is injective at every place, this
is `2ρ_n`, the sum of the positive noncompact roots of the chamber of `c`. -/
def harrisPositiveNoncompactRootSum {n : ℕ} {I : Type*} [DecidableEq I] (d : I)
    (c : I → Fin n → ℤ) (i : I) (j : Fin n) : ℤ :=
  ∑ a, ∑ b, if c i b < c i a ∧ harrisRootVector i a b ∉ harrisUnitaryCompactLie n I d then
    ((if j = a then 1 else 0) - (if j = b then 1 else 0)) else 0

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (coeff : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "Places" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra
local notation "𝔲" => HarrisUnitaryLieAlgebra n Places
local notation "ι" => harrisPacketUnitaryPairInclusion D C
local notation "ξ" => ℂ ⊗[L] W

local instance harrisDiscreteSeriesLowestKTypePlacesFintype : Fintype Places :=
  Fintype.ofFinite Places

/-- For a diagonal grading `c` and a diagonal weight `μ`, the vectors of the summand `S` on
which every element of the compact Lie algebra supported on the entries `(a, b)` with
`c i b < c i a` (the span of the compact root vectors positive on `c`) acts by zero, and on
which every diagonal element `X` acts by `∑ i, ∑ a, μ i a * X i a a`. The Lie algebra acts
through `harrisPacketUnitaryPairInclusion`. -/
def harrisCompactHighestWeightSpace (P : RealRepresentation.{u,v,w,h} D C)
    (S : Submodule ℂ P.finitePart.toSubmodule) (hL : ∀ X : 𝔤, ∀ x ∈ S, P.lie X x ∈ S)
    (c : Places → Fin n → ℤ) (μ : Places → Fin n → ℂ) : Submodule ℂ S where
  carrier := {x | (∀ X : 𝔲, X ∈ harrisUnitaryCompactLie n Places d₀ →
      (∀ (i : Places) (a b : Fin n), c i a ≤ c i b → X.matrices i a b = 0) →
        restrictLieAction P.lie S hL ((ι).lieHom X) x = 0) ∧
    ∀ X : 𝔲, (∀ (i : Places) (a b : Fin n), a ≠ b → X.matrices i a b = 0) →
      restrictLieAction P.lie S hL ((ι).lieHom X) x = (∑ i, ∑ a, μ i a * X.matrices i a a) • x}
  zero_mem' := ⟨fun _ _ _ => map_zero _, fun _ _ => by rw [map_zero, smul_zero]⟩
  add_mem' := fun {x y} hx hy =>
    ⟨fun X hX hc => by rw [map_add, hx.1 X hX hc, hy.1 X hX hc, add_zero],
      fun X hd => by rw [map_add, hx.2 X hd, hy.2 X hd, smul_add]⟩
  smul_mem' := fun r x hx =>
    ⟨fun X hX hc => by rw [map_smul, hx.1 X hX hc, smul_zero],
      fun X hd => by rw [map_smul, hx.2 X hd, smul_comm]⟩

/-- Borel–Wallach II.5.2 for an irreducible summand of a member of the Harris discrete-series
packet. Under the hypotheses of `HarrisPacketSummandCohomologyStatement` there is an
integral diagonal grading `c`, injective at every place, such that for every vector `v` of
the dual coefficient `ξ^∨` satisfying the highest weight conditions for `c`, with weight `ν`:
the vectors of the summand of weight `ν + 2ρ_n(c)` annihilated by the compact root vectors
positive on `c` form a line; and every nonzero vector of the summand of any diagonal weight
`μ` annihilated by those root vectors has `μ - ν - 2ρ_n(c)` a sum, with natural
coefficients, of roots `e_a - e_b` positive on `c`. Here `2ρ_n(c)` is
`harrisPositiveNoncompactRootSum`. -/
def HarrisDiscreteSeriesLowestKTypeStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D coeff →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation coeff) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C, IsPacketMember D C coeff μ χ P →
  ∀ (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k : K∞, ∀ x ∈ S, P.compactAction k x ∈ S)
    (hL : ∀ X : 𝔤, ∀ x ∈ S, P.lie X x ∈ S),
    IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
      (restrictLieAction P.lie S hL) →
    ∃ c : Places → Fin n → ℤ, (∀ i, Function.Injective (c i)) ∧
      ∀ (v : Module.Dual ℂ ξ) (ν : Places → Fin n → ℂ),
        Kostant.IsProductHighestWeightVectorFor (n := fun _ => n)
          ((contragredientLie (D.coefficientLie coeff)).comp (ι).lieHom)
          (fun i j => (c i j : ℝ)) ν v →
        finrank ℂ (harrisCompactHighestWeightSpace D C P S hL c
            (fun i j => ν i j + harrisPositiveNoncompactRootSum d₀ c i j)) = 1 ∧
        ∀ (wt : Places → Fin n → ℂ) (x : S), x ≠ 0 →
          x ∈ harrisCompactHighestWeightSpace D C P S hL c wt →
          ∃ N : Places → Fin n → Fin n → ℕ, (∀ i a b, c i a ≤ c i b → N i a b = 0) ∧
            ∀ i j, wt i j = ν i j + harrisPositiveNoncompactRootSum d₀ c i j +
              ∑ a, ∑ b, (N i a b : ℂ) * ((if j = a then 1 else 0) - (if j = b then 1 else 0))

end Langlands.RealReductive.Bridge
