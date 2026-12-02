import Langlands.Representation.Conductor.EssentialConductorReduction
import Langlands.Representation.Conductor.EssentialExistenceReduction
import Langlands.Representation.Conductor.SphericalLFactorGenerationFieldReduction

/-!
# The essential-vector and conductor theorems, one field at a time

The propositions of `Langlands.Representation.Conductor.EssentialStatement` and the
existence half `EssentialVectorExistence` are, by definition, statements about every
nonarchimedean local field. This module gives their forms for one field `F`, and proves
the reductions of `Langlands.Representation.Conductor.EssentialConductorReduction` field
by field: Jacquet 2012, Theorem 1 with its uniqueness clause, and JPSS 1981,
Theorem (5.1), hold over `F` as soon as essential vectors exist over `F`. The other
inputs (mirabolic restriction injectivity, the JPSS (5.3) dual comparison, the JPSS 1981
minimality and the epsilon factor against the trivial character) are the all-field
statements. Existence over `F` follows from `SphericalLFactorGenerationAt F` by the
published `exists_isEssentialVector_of_jpss`.
-/

noncomputable section

namespace Langlands.Conductor

open Langlands.GeneralLinear Langlands.Whittaker Langlands.HarmonicAnalysis
open Langlands.RankinSelberg MeasureTheory Polynomial
open Langlands.GeneralLinear.Iwasawa

universe uF uV

/-- `EssentialVectorExistence` for one nonarchimedean local field `F`, given by its
instances: under Jacquet's normalizations, every nonzero Whittaker model of an
irreducible admissible generic representation of `GL_(n+2)(F)` contains an essential
vector. -/
def EssentialVectorExistenceAt (F : Type uF) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Prop :=
  ∀ (n : ℕ)
    [MeasurableSpace (Langlands.GeneralLinear (n + 1) F)]
    [BorelSpace (Langlands.GeneralLinear (n + 1) F)]
    [MeasurableSpace (upperUnipotent (n + 1) F)] [BorelSpace (upperUnipotent (n + 1) F)]
    [MeasurableSpace (LeftUnipotentQuotient n F)] [MeasurableSpace (LeftUnipotentQuotient 0 F)]
    [MeasurableSpace (Langlands.GeneralLinear 1 F)] [BorelSpace (Langlands.GeneralLinear 1 F)]
    (q : ℕ) (ψ : UnitaryAdditiveCharacter F) (abv : AbsoluteValue F ℝ) (ϖ : Fˣ)
    (μ : Measure (LeftUnipotentQuotient n F)) (h : IsJacquetNormalization q ψ abv ϖ μ)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (Langlands.GeneralLinear ((n + 1) + 1) F) V),
    IsGeneric ψ (n + 1) π →
    ∀ ℓ : glFunctionals ψ (n + 1) π, ℓ.val ≠ 0 →
      ∃ w : (coefficientModel π ℓ).toSubmodule, IsEssentialVector h π ℓ w

/-- `EssentialVectorStatement` for one nonarchimedean local field `F`, given by its
instances. -/
def EssentialVectorAt (F : Type uF) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Prop :=
  ∀ (n : ℕ)
    [MeasurableSpace (Langlands.GeneralLinear (n + 1) F)]
    [BorelSpace (Langlands.GeneralLinear (n + 1) F)]
    [MeasurableSpace (upperUnipotent (n + 1) F)] [BorelSpace (upperUnipotent (n + 1) F)]
    [MeasurableSpace (LeftUnipotentQuotient n F)] [MeasurableSpace (LeftUnipotentQuotient 0 F)]
    [MeasurableSpace (Langlands.GeneralLinear 1 F)] [BorelSpace (Langlands.GeneralLinear 1 F)]
    (q : ℕ) (ψ : UnitaryAdditiveCharacter F) (abv : AbsoluteValue F ℝ) (ϖ : Fˣ)
    (μ : Measure (LeftUnipotentQuotient n F)) (h : IsJacquetNormalization q ψ abv ϖ μ)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (Langlands.GeneralLinear ((n + 1) + 1) F) V),
    IsGeneric ψ (n + 1) π →
    ∀ ℓ : glFunctionals ψ (n + 1) π, ℓ.val ≠ 0 →
      ∃! w : (coefficientModel π ℓ).toSubmodule, IsEssentialVector h π ℓ w

/-- `ConductorExponentStatement` for one nonarchimedean local field `F`, given by its
instances. -/
def ConductorExponentAt (F : Type uF) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Prop :=
  ∀ [T2Space F] [TotallyDisconnectedSpace F]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (Langlands.GeneralLinear 1 F)] [BorelSpace (Langlands.GeneralLinear 1 F)]
    [MeasurableSpace (upperUnipotent 1 F)] [BorelSpace (upperUnipotent 1 F)]
    [MeasurableSpace (LeftUnipotentQuotient 0 F)] [BorelSpace (LeftUnipotentQuotient 0 F)]
    (q : ℕ), q = Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation F).integer) →
    ∀ (abv : AbsoluteValue F ℝ) (ϖ : Fˣ), IsUniformizingElement (ValuativeRel.valuation F) ϖ →
      abv (ϖ : F) = (q : ℝ)⁻¹ → (∀ x : F, ValuativeRel.valuation F x = 1 → abv x = 1) →
    ∀ ψ : UnitaryAdditiveCharacter F, HasIntegerConductor ψ →
    ∀ ν : AdditiveHaarMeasure F, IsSelfDual ψ ν →
    ∀ (n : ℕ) {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (Langlands.GeneralLinear (n + 1) F) V),
      IsGeneric ψ n π →
      ∃ (c : ℂˣ) (m : ℕ),
        IsPairEpsilonFactor q ψ abv ν π (rankOneCharacter 1) (c, (m : ℤ)) ∧
        IsNewvectorConductor π m ∧
        Module.finrank ℂ (levelFixedVectors π m) = 1

/-- `EssentialVectorLevelStatement` for one nonarchimedean local field `F`, given by its
instances. -/
def EssentialVectorLevelAt (F : Type uF) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Prop :=
  ∀ [T2Space F] [TotallyDisconnectedSpace F]
    [MeasurableSpace F] [BorelSpace F] (n : ℕ)
    [MeasurableSpace (Langlands.GeneralLinear (n + 1) F)]
    [BorelSpace (Langlands.GeneralLinear (n + 1) F)]
    [MeasurableSpace (upperUnipotent (n + 1) F)] [BorelSpace (upperUnipotent (n + 1) F)]
    [MeasurableSpace (LeftUnipotentQuotient n F)] [MeasurableSpace (LeftUnipotentQuotient 0 F)]
    [MeasurableSpace (Langlands.GeneralLinear 1 F)] [BorelSpace (Langlands.GeneralLinear 1 F)]
    [MeasurableSpace (upperUnipotent 1 F)] [BorelSpace (upperUnipotent 1 F)]
    (q : ℕ) (ψ : UnitaryAdditiveCharacter F) (abv : AbsoluteValue F ℝ) (ϖ : Fˣ)
    (μ : Measure (LeftUnipotentQuotient n F)) (h : IsJacquetNormalization q ψ abv ϖ μ)
    (ν : AdditiveHaarMeasure F), IsSelfDual ψ ν →
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (Langlands.GeneralLinear ((n + 1) + 1) F) V),
      IsGeneric ψ (n + 1) π →
      ∀ ℓ : glFunctionals ψ (n + 1) π, ℓ.val ≠ 0 →
      ∀ w : (coefficientModel π ℓ).toSubmodule, IsEssentialVector h π ℓ w →
      ∀ (c : ℂˣ) (m : ℕ),
        IsPairEpsilonFactor q ψ abv ν π (rankOneCharacter 1) (c, (m : ℤ)) →
        w ∈ levelFixedVectors (V := (coefficientModel π ℓ).toSubmodule)
          (modelRepresentation π ℓ) m

theorem essentialVectorExistence_iff :
    EssentialVectorExistence.{uF, uV} ↔
      ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
        [IsNonarchimedeanLocalField F], EssentialVectorExistenceAt.{uF, uV} F :=
  Iff.rfl

theorem essentialVectorStatement_iff :
    EssentialVectorStatement.{uF, uV} ↔
      ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
        [IsNonarchimedeanLocalField F], EssentialVectorAt.{uF, uV} F :=
  Iff.rfl

theorem conductorExponentStatement_iff :
    ConductorExponentStatement.{uF, uV} ↔
      ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
        [IsNonarchimedeanLocalField F], ConductorExponentAt.{uF, uV} F :=
  Iff.rfl

theorem essentialVectorLevelStatement_iff :
    EssentialVectorLevelStatement.{uF, uV} ↔
      ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
        [IsNonarchimedeanLocalField F], EssentialVectorLevelAt.{uF, uV} F :=
  Iff.rfl

section Field

variable (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Existence of the essential vector over one field** (Jacquet 2012, Theorem 1,
existence part): the clauses of `SphericalLFactorGenerationAt F` are the hypotheses of
the published `exists_isEssentialVector_of_jpss`. -/
theorem essentialVectorExistenceAt_of_generationAt
    (hgen : SphericalLFactorGenerationAt.{uF, uV} F) :
    EssentialVectorExistenceAt.{uF, uV} F := by
  intro n _ _ _ _ _ _ _ _ q ψ abv ϖ μ h V _ _ π hπ ℓ hℓ
  obtain ⟨P, hP, hconv, hpoly, hg⟩ := hgen n q ψ abv ϖ μ h π hπ ℓ hℓ
  exact exists_isEssentialVector_of_jpss h π hπ.2.1.1 ℓ P hP hconv hpoly hg

/-- **Jacquet 2012, Theorem 1 with uniqueness, over one field**, from existence over that
field and mirabolic restriction injectivity. -/
theorem essentialVectorAt_of_existenceAt (hex : EssentialVectorExistenceAt.{uF, uV} F)
    (hmir : MirabolicRestrictionInjectivityStatement.{uF, uV}) :
    EssentialVectorAt.{uF, uV} F := by
  intro n _ _ _ _ _ _ _ _ q ψ abv ϖ μ h V _ _ π hπ ℓ hℓ
  exact existsUnique_isEssentialVector_of_exists h π ℓ hπ.2.1.1
    (hmir F (n + 1) ψ π hπ ℓ hℓ) (hex n q ψ abv ϖ μ h π hπ ℓ hℓ)

/-- **JPSS 1981, Theorem (5.1)(ii), first clause, over one field**, from existence over
that field, mirabolic restriction injectivity and the JPSS (5.3) dual comparison. -/
theorem essentialVectorLevelAt_of_existenceAt (hex : EssentialVectorExistenceAt.{uF, uV} F)
    (hmir : MirabolicRestrictionInjectivityStatement.{uF, uV})
    (hdual : EssentialDualComparisonStatement.{uF, uV}) :
    EssentialVectorLevelAt.{uF, uV} F := by
  intro _ _ _ _ n _ _ _ _ _ _ _ _ _ _ q ψ abv ϖ μ h ν hν V _ _ π hπ ℓ hℓ w hw c m hε
  have h' := h.scaleNegOne
  have hπ' := isGeneric_inverseTransposePullback ψ π hπ
  have hℓ' := scaledDualFunctional_ne_zero ψ π ℓ hℓ
  obtain ⟨w', hw'⟩ := hex n q (ψ.scale (-1)) abv ϖ μ h' (inverseTransposePullback π) hπ'
    (scaledDualFunctional ψ π ℓ) hℓ'
  obtain ⟨C, hC⟩ := hdual F n q ψ abv ϖ μ h h' ν hν π hπ ℓ hℓ w hw
    (scaledDualFunctional ψ π ℓ) rfl w' hw' c m hε
  exact mem_levelFixedVectors_of_rankInclusion_dual_comparison ϖ h.uniformizer m ψ π ℓ w
    w'.val.val C hC (IsEssentialVector.mem_jacquetFixedVectors h hmir π hπ ℓ hℓ hw)
    (IsEssentialVector.right_jacquet_invariant h' hmir _ hπ' _ hℓ' hw')

/-- **JPSS 1981, Theorem (5.1)(i)-(iii), over one field**, from existence over that
field, mirabolic restriction injectivity, the JPSS (5.3) dual comparison, the JPSS 1981
minimality and scaled identity, and the existence of the epsilon factor. The argument is
that of `conductorExponentStatement_of`: rank one is the published Tate case; in rank
`k + 2` the epsilon exponent is nonnegative by the dual comparison, the essential vector
is fixed at that level, and minimality makes that level the line of the essential
vector. -/
theorem conductorExponentAt_of_existenceAt (hex : EssentialVectorExistenceAt.{uF, uV} F)
    (hmir : MirabolicRestrictionInjectivityStatement.{uF, uV})
    (hdual : EssentialDualComparisonStatement.{uF, uV})
    (hmin : ConductorMinimalityStatement.{uF, uV})
    (heps : TrivialCharacterEpsilonStatement.{uF, uV}) :
    ConductorExponentAt.{uF, uV} F := by
  intro _ _ _ _ _ _ _ _ _ _ q hq abv ϖ hϖ habvϖ habvunit ψ hψ ν hν n V _ _ π hπ
  cases n with
  | zero =>
    exact conductorExponent_rankOne_of_localTate F q hq abv ϖ hϖ habvϖ habvunit ψ hψ ν hν
      GodementJacquet.localTateConductor π hπ
  | succ k =>
    let : MeasurableSpace (Langlands.GeneralLinear (k + 1) F) := borel _
    have : BorelSpace (Langlands.GeneralLinear (k + 1) F) := ⟨rfl⟩
    let : MeasurableSpace (upperUnipotent (k + 1) F) := borel _
    have : BorelSpace (upperUnipotent (k + 1) F) := ⟨rfl⟩
    let : MeasurableSpace (LeftUnipotentQuotient k F) := borel _
    have hborel : BorelSpace (LeftUnipotentQuotient k F) := ⟨rfl⟩
    have h : IsJacquetNormalization q ψ abv ϖ (unipotentQuotientHaar F k) :=
      { residueCardinality := hq
        uniformizer := hϖ
        abv_uniformizer := habvϖ
        abv_unit := habvunit
        conductor := hψ
        measure := unipotentQuotientHaar_isCompatible F k
        borel := hborel
        borel_rankOne := inferInstance }
    obtain ⟨⟨c, m⟩, hε⟩ := heps F q hq abv ϖ hϖ habvϖ habvunit ψ hψ ν hν (k + 1) π hπ
    obtain ⟨ℓ, hℓ⟩ := hπ.2.2
    obtain ⟨w, hw⟩ := hex k q ψ abv ϖ _ h π hπ ℓ hℓ
    have huniq : ∀ u : (coefficientModel π ℓ).toSubmodule, IsEssentialVector h π ℓ u → u = w :=
      fun u hu => IsEssentialVector.eq_of_mirabolicRestrictionInjective h π ℓ hπ.2.1.1
        (hmir F (k + 1) ψ π hπ ℓ hℓ) hu hw
    -- the dual essential vector and the dual comparison with the integer exponent `m`
    have h' := h.scaleNegOne
    have hπ' := isGeneric_inverseTransposePullback ψ π hπ
    have hℓ' := scaledDualFunctional_ne_zero ψ π ℓ hℓ
    obtain ⟨w', hw'⟩ := hex k q (ψ.scale (-1)) abv ϖ _ h' (inverseTransposePullback π) hπ'
      (scaledDualFunctional ψ π ℓ) hℓ'
    obtain ⟨C, hC⟩ := hdual F k q ψ abv ϖ _ h h' ν hν π hπ ℓ hℓ w hw
      (scaledDualFunctional ψ π ℓ) rfl w' hw' c m hε
    have hw0 : w.val ≠ 0 := by
      intro hz
      exact IsEssentialVector.ne_zero h π ℓ hw (Subtype.ext hz)
    obtain ⟨hm0, -⟩ := right_level_toNat_invariant_of_dual_comparison ψ (Nat.succ_pos k)
      ϖ hϖ m w.val hw0 _ C
      (hasJacquetDualComparison_of_rankInclusion_scalar ϖ m w.val.val w'.val.val C hC)
      (IsEssentialVector.right_jacquet_invariant h hmir π hπ ℓ hℓ hw)
      (right_invariant_central_translate _ _ w'.val.val
        (IsEssentialVector.right_jacquet_invariant h' hmir _ hπ' _ hℓ' hw'))
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have hlev := essentialVectorLevelAt_of_existenceAt F hex hmir hdual k q ψ abv ϖ _ h ν hν
      π hπ ℓ hℓ w hw c a hε
    obtain ⟨P, hP, -⟩ := hw.1
    have hminw := hmin F k q ψ abv ϖ _ h ν hν π hπ ℓ hℓ P hP c a hε
    have hL : IsLevelLine (modelRepresentation π ℓ) a w := by
      refine ⟨hlev, fun b hb v hv => ?_, ?_⟩
      · by_contra hv0
        have hle := (hminw b v hv).1 hv0
        omega
      · exact exists_eq_smul_of_mem_levelFixedVectors h hw huniq hP
          (fun v hv => (hminw a v hv).2 rfl)
    exact ⟨c, a, hε, isNewvectorConductor_and_finrank_of_essential h π hπ ℓ hℓ w hw a hL⟩

end Field

end Langlands.Conductor
