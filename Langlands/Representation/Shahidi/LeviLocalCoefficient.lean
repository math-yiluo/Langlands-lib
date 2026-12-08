import Langlands.Representation.Shahidi.LeviJacquetIntegral
import Langlands.Representation.Shahidi.JacquetInduced
import Langlands.Representation.Shahidi.LocalCoefficientGammaStatement

/-! # Shahidi's local coefficient on Levi-stabilized Jacquet integrals

The predicates of the local-coefficient chain, each the published definition with the
Jacquet predicates `HasJacquetIntegral` and `HasSwappedJacquetIntegral` replaced by
`HasLeviJacquetIntegral` and `HasLeviSwappedJacquetIntegral`:

* `SatisfiesLeviLocalCoefficientEquation`, `IsLeviLocalCoefficientAt` and
  `IsLeviLocalCoefficient` (from `SatisfiesLocalCoefficientEquation`,
  `IsLocalCoefficientAt` and `IsLocalCoefficient`);
* `IsLeviShahidiLocalCoefficientFor` and `IsLeviShahidiLocalCoefficient` (from
  `IsShahidiLocalCoefficientFor` and `IsShahidiLocalCoefficient`);
* `IsLeviSourceJacquetFunctional` and `IsLeviTargetJacquetFunctional` (from
  `IsSourceJacquetFunctional` and `IsTargetJacquetFunctional` on `ShahidiSourceSpace` and
  `ShahidiTargetSpace`);
* `IsLeviLocalCoefficientGammaComparison` (from `IsLocalCoefficientGammaComparison`).
-/

noncomputable section

open MeasureTheory

universe uF uH uV

namespace Langlands.Shahidi

open HarmonicAnalysis RankinSelberg

section Generic

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [MeasurableSpace F]
variable {H : Type uH} [Group H] [TopologicalSpace H]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (m n : ℕ) (ψ : UnitaryAdditiveCharacter F) (ρ : Representation ℂ H V)
  (ℓ ℓ' : V →ₗ[ℂ] ℂ) (μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F))
  (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F))

/-- Equation (0.3) for one function `f` and one complex number `c`, with Levi-stabilized
Jacquet integrals: `c` is nonzero; the intertwining integral `A f` of (0.1) exists
(against `μ`); the Jacquet integral (0.2) of `f` stabilizes to `z` relative to
`N_(n+1) × N_(m+1)` (against `μJ`, functional `ℓ`); the swapped Jacquet integral of `A f`
stabilizes to `z'` relative to `N_(m+1) × N_(n+1)` (against `μJ'`, functional `ℓ'`); and
`z' = c⁻¹ z`. -/
def SatisfiesLeviLocalCoefficientEquation
    (f : Langlands.GeneralLinear (m + 1 + (n + 1)) F → V) (c : ℂ) : Prop :=
  c ≠ 0 ∧
    ∃ (A : Langlands.GeneralLinear (m + 1 + (n + 1)) F → V) (z z' : ℂ),
      HasIntertwiningIntegral (m + 1) (n + 1) ρ μ f A ∧
      HasLeviJacquetIntegral m n ψ ℓ μJ f z ∧
      HasLeviSwappedJacquetIntegral m n ψ ℓ' μJ' A z' ∧
      z' = c⁻¹ * z

/-- `c` is the local coefficient on the set of functions `S` for the Levi-stabilized
Jacquet integrals: equation (0.3) holds with the same `c` for every `f ∈ S`. -/
def IsLeviLocalCoefficientAt (S : Set (Langlands.GeneralLinear (m + 1 + (n + 1)) F → V))
    (c : ℂ) : Prop :=
  ∀ f ∈ S, SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' μ μJ μJ' f c

variable (q : ℕ)

/-- The rational function `C` of `q^(-s)` is the local coefficient of the family of
function sets `S s` for the Levi-stabilized Jacquet integrals: on some right half-plane,
the denominator of `C` does not vanish at `q^(-s)`, some `f ∈ S s` has a nonzero
Levi-stabilized Jacquet integral, and every `f ∈ S s` satisfies (0.3) with
`c = C(q^(-s))`. -/
def IsLeviLocalCoefficient
    (S : ℂ → Set (Langlands.GeneralLinear (m + 1 + (n + 1)) F → V))
    (C : RatFunc ℂ) : Prop :=
  ∃ a : ℝ, ∀ s : ℂ, a < s.re →
    C.denom.eval (spectralPoint q s) ≠ 0 ∧
    (∃ f ∈ S s, ∃ z, HasLeviJacquetIntegral m n ψ ℓ μJ f z ∧ z ≠ 0) ∧
    IsLeviLocalCoefficientAt m n ψ ρ ℓ ℓ' μ μJ μJ' (S s)
      (RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) C)

end Generic

end Langlands.Shahidi

namespace Langlands.PadicField.TopologicalData

open Langlands.Shahidi GeneralLinear MeasureTheory HarmonicAnalysis Whittaker

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

section LocalCoefficient

variable {m n : ℕ}
variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

variable [MeasurableSpace F.Carrier]

/-- `C` is Shahidi's local coefficient `C_χ(s, π₁ ⊗ π₂)` for the fixed standard Whittaker
functionals `λ₁` of `π₁` and `λ₂` of `π₂`, with Levi-stabilized Jacquet integrals: the
generic `IsLeviLocalCoefficient` for the p-adic `I(s, π₁ ⊗ π₂)`, the functional `λ₁ ⊗ λ₂`
on both sides, the measure `μ` of (0.1), the measures `μJ`, `μJ'` of the two Jacquet
integrals, and `q` the residue cardinality. -/
def IsLeviShahidiLocalCoefficientFor
    (ψ : letI := T.topology; UnitaryAdditiveCharacter F.Carrier)
    (μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))
    (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier))
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (C : RatFunc ℂ) : Prop :=
  letI := T.topology
  letI := localCoefficientGammaTopologicalRing T
  IsLeviLocalCoefficient m n ψ
    (pairRepresentation (Nat.add_one_pos m) (Nat.add_one_pos n) π₁ π₂)
    (pairFunctional ℓ₁ ℓ₂) (pairFunctional ℓ₁ ℓ₂) μ μJ μJ' T.residueCardinality
    (fun s => T.shahidiSourceFunctions π₁ π₂ s) C

/-- `C` is Shahidi's local coefficient `C_χ(s, π₁ ⊗ π₂)` with Levi-stabilized Jacquet
integrals, quantified over the admissible choices: `π₁` and `π₂` have nonzero standard
Whittaker functionals, and `C` is the local coefficient for every choice of nonzero
standard Whittaker functionals `λ₁` of `π₁` and `λ₂` of `π₂`. -/
def IsLeviShahidiLocalCoefficient
    (ψ : letI := T.topology; UnitaryAdditiveCharacter F.Carrier)
    (μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))
    (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)) (C : RatFunc ℂ) : Prop :=
  letI := T.topology
  (∃ ℓ₁ ∈ glFunctionals ψ m π₁, ∃ ℓ₂ ∈ glFunctionals ψ n π₂, ℓ₁ ≠ 0 ∧ ℓ₂ ≠ 0) ∧
    ∀ ℓ₁ ∈ glFunctionals ψ m π₁, ∀ ℓ₂ ∈ glFunctionals ψ n π₂, ℓ₁ ≠ 0 → ℓ₂ ≠ 0 →
      T.IsLeviShahidiLocalCoefficientFor π₁ π₂ ψ μ μJ μJ' ℓ₁ ℓ₂ C

end LocalCoefficient

section JacquetFunctional

variable [MeasurableSpace F.Carrier]

variable {m n : ℕ} (s : ℂ)
variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
variable (ψ : letI := T.topology; UnitaryAdditiveCharacter F.Carrier)
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)

/-- The graph of a total Levi-stabilized Jacquet functional on the actual source
`I(s, π₁ ⊗ π₂)`: the Jacquet integral of every section stabilizes relative to
`N_(n+1) × N_(m+1)` to the value of `Λ`. -/
def IsLeviSourceJacquetFunctional
    (μ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))
    (Λ : T.ShahidiSourceSpace (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ →ₗ[ℂ] ℂ) :
    Prop :=
  letI := T.topology
  letI := localCoefficientGammaTopologicalRing T
  ∀ f, HasLeviJacquetIntegral m n ψ (pairFunctional ℓ₁ ℓ₂) μ
    (T.shahidiSourceEval (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ f) (Λ f)

/-- The graph of a total Levi-stabilized Jacquet functional on the actual target
`I(-s, π₂ ⊗ π₁)`: the swapped Jacquet integral of every section stabilizes relative to
`N_(m+1) × N_(n+1)` to the value of `Λ`. -/
def IsLeviTargetJacquetFunctional
    (μ : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier))
    (Λ : T.ShahidiTargetSpace (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ →ₗ[ℂ] ℂ) :
    Prop :=
  letI := T.topology
  letI := localCoefficientGammaTopologicalRing T
  ∀ f, HasLeviSwappedJacquetIntegral m n ψ (pairFunctional ℓ₂ ℓ₁) μ
    (T.shahidiTargetEval (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ f) (Λ f)

end JacquetFunctional

end Langlands.PadicField.TopologicalData

namespace Langlands.Shahidi

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis Whittaker GeneralLinear RankinSelberg

/-- For the measures `μ` of the intertwining integral `A(s, π, w_(m,n))` and `μJ`, `μJ'`
of the Levi-stabilized Jacquet functionals on `I(s, π₁ ⊗ π₂)` and `I(-s, π₂ ⊗ π₁)`, the
local coefficient `C_χ(s, π₁ ⊗ π₂)` exists and equals `ω(-1)^(m+1) γ(s, π₁ × π̃₂, ψ)`,
with the gamma factor taken for the self-dual measure `ν`. Both rational functions are
evaluated at `q^{-s}`. -/
def IsLeviLocalCoefficientGammaComparison {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : Representation ℂ (Langlands.GeneralLinear (m + 1) F.Carrier) V₁)
    (π₂ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) V₂)
    (ω : F.Carrierˣ →* ℂˣ)
    (μ μJ : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))
    (μJ' : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)) :
    Prop :=
  letI := F.canonicalTopologicalData.topology
  letI := borel F.Carrier
  haveI := F.canonicalTopologicalData.generalLinearTopologicalGroup (n + 1)
  ∃ C G : RatFunc ℂ,
    F.canonicalTopologicalData.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C ∧
    IsPadicSymmetricGammaFactor F ψ ν.val π₁ (smoothContragredient π₂) G ∧
    C = ((ω (-1) : ℂˣ) : ℂ) ^ (m + 1) • G

end Langlands.Shahidi
