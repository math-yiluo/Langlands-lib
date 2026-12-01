import Langlands.LocalField.Canonical
import Langlands.Representation.Conductor.EssentialStatement

/-!
# The essential vector and the conductor exponent over p-adic fields

`EssentialVectorStatement`, `ConductorExponentStatement` and
`EssentialVectorLevelStatement` (Jacquet 2012, Theorem 1 with its uniqueness clause;
Jacquet, Piatetski-Shapiro and Shalika 1981, Theorem (5.1)) for the field `K.Carrier` of
a p-adic field `K`, with its canonical topology, valuation and local-field structure, in
place of an arbitrary nonarchimedean local field. The binders after the field and the
conclusions are those of the general propositions.
-/

noncomputable section

namespace Langlands.Conductor

open Langlands.GeneralLinear Langlands.Whittaker Langlands.HarmonicAnalysis
open Langlands.RankinSelberg MeasureTheory Polynomial
open Langlands.GeneralLinear.Iwasawa

universe uF uV

/-- Jacquet 2012, Theorem 1 (printed page 517) and the uniqueness clause after it, over
p-adic fields. Let `K` be a p-adic field with its canonical topology, valuation and
local-field structure, with Jacquet's normalizations `h` (residue cardinality `q`,
normalized absolute value, `ψ` of conductor `O`, quotient measure `μ` from the Haar
measures giving `GL_(n+1)(O)` and `N_(n+1)(O)` mass one). For an irreducible admissible
generic representation `π` of `GL_(n+2)(K)` and a nonzero `ψ`-Whittaker functional `ℓ`,
exactly one vector of the Whittaker model of `ℓ` is essential. -/
def PadicEssentialVectorStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : PadicField.{uF} p),
    letI := K.canonicalTopologicalData.topology
    letI := K.canonicalTopologicalData.valuativeRel
    letI := K.canonicalTopologicalData.localField
    ∀ (n : ℕ)
      [MeasurableSpace (Langlands.GeneralLinear (n + 1) K.Carrier)]
      [BorelSpace (Langlands.GeneralLinear (n + 1) K.Carrier)]
      [MeasurableSpace (upperUnipotent (n + 1) K.Carrier)]
      [BorelSpace (upperUnipotent (n + 1) K.Carrier)]
      [MeasurableSpace (LeftUnipotentQuotient n K.Carrier)]
      [MeasurableSpace (LeftUnipotentQuotient 0 K.Carrier)]
      [MeasurableSpace (Langlands.GeneralLinear 1 K.Carrier)]
      [BorelSpace (Langlands.GeneralLinear 1 K.Carrier)]
      (q : ℕ) (ψ : UnitaryAdditiveCharacter K.Carrier) (abv : AbsoluteValue K.Carrier ℝ)
      (ϖ : K.Carrierˣ) (μ : Measure (LeftUnipotentQuotient n K.Carrier))
      (h : IsJacquetNormalization q ψ abv ϖ μ)
      {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (Langlands.GeneralLinear ((n + 1) + 1) K.Carrier) V),
      IsGeneric ψ (n + 1) π →
      ∀ ℓ : glFunctionals ψ (n + 1) π, ℓ.val ≠ 0 →
        ∃! w : (coefficientModel π ℓ).toSubmodule, IsEssentialVector h π ℓ w

/-- JPSS 1981, Theorem (5.1)(i)-(iii) (printed page 211), in every rank `n + 1`, over
p-adic fields. Let `K` be a p-adic field with its canonical topology, valuation and
local-field structure, `q` the residue cardinality, `abv` the normalized absolute value,
`ψ` of conductor `O` and `ν` self-dual for `ψ`. For an irreducible admissible generic
representation `π` of `GL_(n+1)(K)`, the epsilon factor of `π` against the trivial
character of `GL_1` is `c q^(-ms)` with `m` a natural number, the vectors fixed by the
level-`m` subgroup `K_(n+1)(m)` form a line, and no lower level fixes a nonzero
vector. -/
def PadicConductorExponentStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : PadicField.{uF} p),
    letI := K.canonicalTopologicalData.topology
    letI := K.canonicalTopologicalData.valuativeRel
    letI := K.canonicalTopologicalData.localField
    ∀ [T2Space K.Carrier] [TotallyDisconnectedSpace K.Carrier]
      [MeasurableSpace K.Carrier] [BorelSpace K.Carrier]
      [MeasurableSpace (Langlands.GeneralLinear 1 K.Carrier)]
      [BorelSpace (Langlands.GeneralLinear 1 K.Carrier)]
      [MeasurableSpace (upperUnipotent 1 K.Carrier)]
      [BorelSpace (upperUnipotent 1 K.Carrier)]
      [MeasurableSpace (LeftUnipotentQuotient 0 K.Carrier)]
      [BorelSpace (LeftUnipotentQuotient 0 K.Carrier)]
      (q : ℕ), q = Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation K.Carrier).integer) →
    ∀ (abv : AbsoluteValue K.Carrier ℝ) (ϖ : K.Carrierˣ),
      IsUniformizingElement (ValuativeRel.valuation K.Carrier) ϖ →
      abv (ϖ : K.Carrier) = (q : ℝ)⁻¹ →
      (∀ x : K.Carrier, ValuativeRel.valuation K.Carrier x = 1 → abv x = 1) →
    ∀ ψ : UnitaryAdditiveCharacter K.Carrier, HasIntegerConductor ψ →
    ∀ ν : AdditiveHaarMeasure K.Carrier, IsSelfDual ψ ν →
    ∀ (n : ℕ) {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (Langlands.GeneralLinear (n + 1) K.Carrier) V),
      IsGeneric ψ n π →
      ∃ (c : ℂˣ) (m : ℕ),
        IsPairEpsilonFactor q ψ abv ν π (rankOneCharacter 1) (c, (m : ℤ)) ∧
        IsNewvectorConductor π m ∧
        Module.finrank ℂ (levelFixedVectors π m) = 1

/-- JPSS 1981, Theorem (5.1)(ii) (printed page 211), first clause, in rank `n + 2`, with
the essential vector of Jacquet 2012, Theorem 1, over p-adic fields. Let `K` be a p-adic
field with its canonical topology, valuation and local-field structure. Under Jacquet's
normalizations `h` and with `ν` self-dual for `ψ`, if `c q^(-ms)` is the epsilon factor
of an irreducible admissible generic `π` against the trivial character of `GL_1`, then
every essential vector of a nonzero Whittaker model of `π` is fixed by the level-`m`
subgroup `K_(n+2)(m)`. -/
def PadicEssentialVectorLevelStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : PadicField.{uF} p),
    letI := K.canonicalTopologicalData.topology
    letI := K.canonicalTopologicalData.valuativeRel
    letI := K.canonicalTopologicalData.localField
    ∀ [T2Space K.Carrier] [TotallyDisconnectedSpace K.Carrier]
      [MeasurableSpace K.Carrier] [BorelSpace K.Carrier] (n : ℕ)
      [MeasurableSpace (Langlands.GeneralLinear (n + 1) K.Carrier)]
      [BorelSpace (Langlands.GeneralLinear (n + 1) K.Carrier)]
      [MeasurableSpace (upperUnipotent (n + 1) K.Carrier)]
      [BorelSpace (upperUnipotent (n + 1) K.Carrier)]
      [MeasurableSpace (LeftUnipotentQuotient n K.Carrier)]
      [MeasurableSpace (LeftUnipotentQuotient 0 K.Carrier)]
      [MeasurableSpace (Langlands.GeneralLinear 1 K.Carrier)]
      [BorelSpace (Langlands.GeneralLinear 1 K.Carrier)]
      [MeasurableSpace (upperUnipotent 1 K.Carrier)]
      [BorelSpace (upperUnipotent 1 K.Carrier)]
      (q : ℕ) (ψ : UnitaryAdditiveCharacter K.Carrier) (abv : AbsoluteValue K.Carrier ℝ)
      (ϖ : K.Carrierˣ) (μ : Measure (LeftUnipotentQuotient n K.Carrier))
      (h : IsJacquetNormalization q ψ abv ϖ μ)
      (ν : AdditiveHaarMeasure K.Carrier), IsSelfDual ψ ν →
      ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (Langlands.GeneralLinear ((n + 1) + 1) K.Carrier) V),
        IsGeneric ψ (n + 1) π →
        ∀ ℓ : glFunctionals ψ (n + 1) π, ℓ.val ≠ 0 →
        ∀ w : (coefficientModel π ℓ).toSubmodule, IsEssentialVector h π ℓ w →
        ∀ (c : ℂˣ) (m : ℕ),
          IsPairEpsilonFactor q ψ abv ν π (rankOneCharacter 1) (c, (m : ℤ)) →
          w ∈ levelFixedVectors (V := (coefficientModel π ℓ).toSubmodule)
            (modelRepresentation π ℓ) m

/-- The corrected essential-vector and conductor theorems over p-adic fields: Jacquet
2012, Theorem 1 with its uniqueness clause, and JPSS 1981, Theorem (5.1), for the field
of a p-adic field with its canonical structures. -/
def PadicEssentialConductorStatement : Prop :=
  PadicEssentialVectorStatement.{uF, uV} ∧ PadicConductorExponentStatement.{uF, uV} ∧
    PadicEssentialVectorLevelStatement.{uF, uV}

end Langlands.Conductor
