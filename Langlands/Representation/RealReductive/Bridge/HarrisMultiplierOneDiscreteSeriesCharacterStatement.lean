import Langlands.Shimura.PEL.HarrisEllipticWeylDenominator
import Langlands.Shimura.PEL.HarrisRankTwoCharacterRestriction
import Langlands.Shimura.PEL.HarrisUnitaryShiftedParameter

/-! # Harish-Chandra's character formula on the multiplier-one Harris group

The specialization of Harish-Chandra's character formula for the discrete series on a
compact Cartan subgroup (Harish-Chandra, *Discrete series II*, 1966, §41, Theorem 16) to
the multiplier-one subgroup `H = ker ν` of the real points of a Harris similitude group,
phrased with the Library's Harris objects: the summand action
`harrisSummandAction`, the lower Verma central characters `VermaShifted.character` in each
matrix block, the regular character functions `IsMultiplierOneRegularCharacter`, and the
signature-subgroup alternants and Weyl denominator on diagonal tuples. -/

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
local notation "I" => (E →+* ℝ)
local notation "W" => (I → Equiv.Perm (Fin n))
local notation "ε" => (-1 : ℂ) ^ (n - 1)
local notation "hn" => Nat.zero_lt_of_lt D.rank_gt_one
local notation "j" => (harrisPacketUnitaryPairInclusion D C).lieHom
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩

/-- Harish-Chandra's character formula for an irreducible summand of the restriction to
the multiplier-one group `H` of a discrete series of the Harris similitude group.

Let `P` be a discrete series with central character `χ⁻¹` and `S` an irreducible
`(𝔤, K)`-submodule of its compact-finite vectors, on whose Hilbert closure `H` acts by
`harrisSummandAction`. Suppose that in every matrix block `τ` of the complexified Lie
algebra of `H` the Gelfand central elements act on `S` by the lower Verma central
character of the diagonal weight `ν τ`. Then there are a regular character function `Ψ` of
this action, a strictly decreasing integral weight `ℓ τ` in every block whose entries are
a permutation of the shifted coordinates `ν τ p + p`, and a family `e` of permutations,
such that at every element of `H` whose matrices are diagonal with distinct entries `d`,
`Ψ` is `(-1)^(n-1)` times the sign of `e` times the signature-subgroup alternant of the
monomial `∏ y_{τ, e_τ⁻¹ i} ^ ℓ_{τ, i}`, divided by the Weyl denominator. -/
def HarrisMultiplierOneDiscreteSeriesCharacterStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  letI : Fintype (E →+* ℝ) := Fintype.ofFinite I
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), μ.IsHaarMeasure →
    ∀ (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsDiscreteSeries μ)
      (hχ : HasCentralCharacter σ P.linearAction χ⁻¹)
      (S : Submodule ℂ P.finitePart.toSubmodule)
      (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S),
      IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
        (restrictLieAction P.lie S hL) →
      ∀ ν : I → Fin n → ℂ,
        (∀ (τ : I) (k : ℕ), lift ((restrictLieAction P.lie S hL).comp j)
            (harrisUnitaryBlockEnvelopingInclusion τ (VermaCentral.gel n k)) =
          VermaShifted.character n (ν τ)
            ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩ • 1) →
        let R₀ := harrisSummandAction P hP.1 hχ S hK hL
        letI : CompleteSpace (harrisSummandClosure P S) :=
          (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
        ∃ (Ψ : H → ℂ) (e : W) (ℓ : I → Fin n → ℤ),
          (∀ τ, StrictAnti (ℓ τ)) ∧
          (∀ τ, ∃ s : Equiv.Perm (Fin n), ∀ p, ((ℓ τ (s p) : ℤ) : ℂ) = ν τ p + (p.val : ℂ)) ∧
          IsMultiplierOneRegularCharacter D C (fun g => R₀ g) μ χ Ψ ∧
          ∀ (g : H) (d : I → Fin n → ℂˣ), (∀ τ, Function.Injective (d τ)) →
            (∀ τ, pointMatrices D C g.val τ = Matrix.diagonal (fun i => (d τ i : ℂ))) →
            Ψ g = ε * harrisWeylSign ℂ e *
              (harrisSignatureWeylAlternant C.distinguished (hn)
                  (fun y => ∏ τ, ∏ i, y τ ((e τ).symm i) ^ ℓ τ i)
                  (fun τ i => (d τ i : ℂ)) /
                harrisWeylDenominator (fun τ i => (d τ i : ℂ)))

end Langlands.RealReductive.Bridge
