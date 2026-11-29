import Langlands.JacquetLanglands.CorrespondenceInputs.SquareIntegrableTransfer
import Langlands.JacquetLanglands.CorrespondenceInputs.UnitaryDivisionTransfer
import Langlands.JacquetLanglands.DivisionEllipticOrthogonalityStatement
import Langlands.JacquetLanglands.DivisionEllipticCompletenessStatement
import Langlands.JacquetLanglands.DivisionEllipticCompletenessReduction
import Langlands.JacquetLanglands.DivisionEllipticOrthogonalityReduction
import Langlands.JacquetLanglands.TransportedEllipticCharacter
import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.Representation.Classification.SquareIntegrableLanglandsClassificationReduction
import Langlands.Representation.Smooth.Schur.Proof

/-!
# Existence of the Jacquet–Langlands transfer of a square-integrable representation, from its
inputs
-/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory Langlands.Classification Langlands.CentralSimple Langlands.BaseChange
open scoped NNReal

universe u uV uW

section Lemmas

/-- The carrier of an irreducible representation is nonzero. -/
private theorem nontrivial_of_isIrreducible {G : Type*} [Group G] {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ G W} (h : ρ.IsIrreducible) : Nontrivial W := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp h
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every element of the centre of `GL_n(F)` is a scalar matrix. -/
private theorem exists_scalarToCenter_eq (z : Subgroup.center (GeneralLinear n F)) :
    ∃ a : Fˣ, GeneralLinear.scalarToCenter a = z := by
  have hz : (z : GeneralLinear n F) ∈ (Matrix.GeneralLinearGroup.scalar (Fin n)).range :=
    (Matrix.GeneralLinearGroup.center_eq_range_scalar (n := Fin n) (R := F)).le z.2
  obtain ⟨a, ha⟩ := hz
  exact ⟨a, Subtype.ext ha⟩

/-- An element of `Fˣ` whose normalized absolute value is not `1`, raised to a positive power. -/
private theorem exists_determinantNorm_scalar_ne_one (hn : 0 < n) :
    ∃ a : Fˣ, ((determinantNorm F n
      (GeneralLinear.scalarToCenter (n := n) a : GeneralLinear n F) : ℝ≥0) : ℝ) ≠ 1 := by
  obtain ⟨a, ha⟩ := Plancherel.fieldOrderUnits_surjective F (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨a, fun h1 => ?_⟩
  have hdet : GeneralLinear.determinant (GeneralLinear.scalar a : GeneralLinear n F) = a ^ n := by
    ext
    simp [GeneralLinear.determinant, GeneralLinear.scalar]
  have hu : Plancherel.fieldNormUnits F (a ^ n) = 1 := by
    rw [← hdet]
    exact Units.ext (NNReal.eq h1)
  rw [Plancherel.fieldNormUnits_eq_one_iff, map_pow, ha, ← ofAdd_nsmul] at hu
  have h2 : (n • (1 : ℤ)) = 0 := ofAdd_eq_one.mp hu
  simp only [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h2
  omega

/-- An essentially square-integrable representation of `GL_n(F)`, `0 < n`, on a nonzero space
with a unitary central character is square-integrable. -/
private theorem isSquareIntegrable_of_essential_of_unitary [Nontrivial V] (hn : 0 < n)
    {ρ : Representation ℂ (GeneralLinear n F) V} (h : IsEssentiallySquareIntegrable ρ)
    (c : UnitaryCentralCharacter ρ) : IsSquareIntegrable ρ := by
  obtain ⟨s, hs⟩ := h
  let _ := centralQuotientMeasurableSpace F n
  have _ := centralQuotientBorelSpace F n
  obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_centralQuotient F n
  obtain ⟨_, cs, _⟩ := hs μ
  have c0 : UnitaryCentralCharacter
      (realPowerTwist (determinantNorm F n) (-(0 : ℝ)) ρ) := by
    simpa only [neg_zero, realPowerTwist_zero] using c
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨a, ha⟩ := exists_determinantNorm_scalar_ne_one (F := F) hn
  have hs0 : s = 0 := exponent_eq_of_unitaryCentralCharacter (determinantNorm F n) cs c0 hv
    (GeneralLinear.scalarToCenter a) ha
  simpa only [hs0, neg_zero, realPowerTwist_zero] using hs

end Lemmas

/-- `SquareIntegrableTransferExistenceStatement` follows from the existence of the inverse
transfer for representations of `Dˣ` with unitary central character and the elliptic
orthogonality and completeness statements read on `Dˣ / Z(Dˣ)`. -/
def SquareIntegrableTransferReductionStatement : Prop :=
  UnitaryDivisionTransferExistenceStatement.{u, uV, uW} →
  DivisionEllipticOrthogonalityStatement.{u, uV} →
  DivisionEllipticCompletenessStatement.{u, uV, uW} →
  SquareIntegrableTransferExistenceStatement.{u, uV, uW}

/-- The forward transfer follows by combining the orthogonality and completeness of the
transported character pairing with the existence of inverse transfer. -/
theorem squareIntegrableTransferExistence_of_inputs :
    SquareIntegrableTransferReductionStatement.{u, uV, uW} := by
  intro hE hO hC F _ _ _ _ _ D _ _ _ _ _ _ n hdim A hirr hsq
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have := isTopologicalRing F D
  let _ : MeasurableSpace (Dˣ ⧸ Subgroup.center Dˣ) := borel _
  have _ : BorelSpace (Dˣ ⧸ Subgroup.center Dˣ) := ⟨rfl⟩
  let ν : Measure (Dˣ ⧸ Subgroup.center Dˣ) := Measure.haar
  have hdeg : reducedDegree F D = n := by
    have h := (reducedNorm_degree_spec F D).2
    rw [hdim, ← pow_two] at h
    exact (Nat.pow_left_injective two_ne_zero h).symm
  have hn : 0 < n := hdeg ▸ reducedDegree_pos F D
  have hcorr : ∀ g' : Dˣ, IsRegular F D g' → ∃ g : GeneralLinear n F, Corresponds F D g g' := by
    rw [← hdeg]
    exact exists_corresponds F D
  have hA : IsAdmissible A.representation := hsq.isAdmissible
  obtain ⟨cA⟩ : Nonempty (UnitaryCentralCharacter A.representation) := by
    let _ := centralQuotientMeasurableSpace F n
    have _ := centralQuotientBorelSpace F n
    obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_centralQuotient F n
    obtain ⟨_, c, _⟩ := hsq μ
    exact ⟨c⟩
  let ω := cA.character.comp GeneralLinear.scalarToCenter
  have hω : HasScalarCharacter A.representation GeneralLinear.scalar ω :=
    fun a v => cA.acts (GeneralLinear.scalarToCenter a) v
  have hωu : ∀ a : Fˣ, ‖(ω a : ℂ)‖ = 1 :=
    fun a => cA.norm_eq_one (GeneralLinear.scalarToCenter a)
  -- character values of `A` on the regular elliptic set
  have hHC : HasRegularSemisimpleCharacterValues.{u, uV} F n :=
    BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero.{u, uV} F n
  let ΘA : {g : GeneralLinear n F // IsRegularElliptic g} → ℂ := fun g =>
    (hHC A.representation hA hirr g.val g.2.1).choose
  have hΘA : ∀ g, HasCharacterValue A.representation hA g.val (ΘA g) := fun g =>
    (hHC A.representation hA hirr g.val g.2.1).choose_spec
  -- a representation of `Dˣ` whose character is not orthogonal to that of `A`
  obtain ⟨B, hB, hBirr, hBω, ΘB, hΘB, p, hp, hp0, -, hpne⟩ :=
    hC F D n hdim ν A.representation hsq hirr ω hω ΘA hΘA
  have hp_ex : ∃ q, p q ≠ 0 := by
    by_contra! hzero
    apply hpne
    simp only [hzero, integral_zero]
  obtain ⟨q, hq⟩ := hp_ex
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective q
  have hg'reg : IsRegular F D g' := by
    by_contra h
    exact hq (hp0 g' h)
  obtain ⟨g, hg⟩ := hcorr g' hg'reg
  have hΘBne : ΘB g' ≠ 0 := by
    intro hzero
    apply hq
    rw [hp g g' hg, hzero, star_zero, mul_zero]
  -- its Jacquet–Langlands partner
  obtain ⟨A', hpair⟩ := hE F D n hdim B hBirr hB ⟨ω, hBω, hωu⟩
  have hpair' : IsJacquetLanglandsPair F D n A'.representation B.representation := hpair
  have hA' : IsAdmissible A'.representation := hpair'.isAdmissible
  have hirr' : A'.representation.IsIrreducible := hpair'.isIrreducible
  have : Nontrivial A' := nontrivial_of_isIrreducible (ρ := A'.representation) hirr'
  -- compare the two scalar actions at a matched pair with nonzero character
  obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter A'.representation hA' hirr'
  obtain ⟨b, hbA, hbB⟩ := hpair'.2.2.2.2.2.2 g g' hg
  have hbne : b ≠ 0 := by rwa [hbB.unique (hΘB g')]
  have hχ_ω (z : Fˣ) : χ (GeneralLinear.scalarToCenter z) = ω z := by
    apply Units.ext
    have heq := hpair'.character_eq (hg.scalar_mul z)
      (hasCharacterValue_mul_left_of_scalar hbA (hχ (GeneralLinear.scalarToCenter z)))
      (hasCharacterValue_mul_left_of_scalar hbB (hBω z))
    have hsign : ((-1 : ℂ) ^ (n - 1) * b) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hbne
    apply mul_right_cancel₀ hsign
    exact heq.trans (by ring)
  let cA' : UnitaryCentralCharacter A'.representation :=
    ⟨cA.character, cA.isOpen_ker, cA.norm_eq_one, fun z v => by
      obtain ⟨a, rfl⟩ := exists_scalarToCenter_eq z
      rw [hχ, hχ_ω]
      rfl⟩
  have hsq' : IsSquareIntegrable A'.representation :=
    isSquareIntegrable_of_essential_of_unitary hn hpair'.isEssentiallySquareIntegrable cA'
  -- character values of `A'`
  let ΘA' : {g : GeneralLinear n F // IsRegularElliptic g} → ℂ := fun g =>
    (hHC A'.representation hA' hirr' g.val g.2.1).choose
  have hΘA' : ∀ g, HasCharacterValue A'.representation hA' g.val (ΘA' g) := fun g =>
    (hHC A'.representation hA' hirr' g.val g.2.1).choose_spec
  -- the orthogonality relation for `A` and `A'`
  obtain ⟨p₂, hp₂, hp₂0, -, hint₂⟩ :=
    hO F D n hdim ν A.representation A'.representation hsq hsq' hirr hirr' cA cA' rfl ΘA ΘA'
      hΘA hΘA'
  have hrel : ∀ q, p₂ q = (-1) ^ (n - 1) * p q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g' =>
      by_cases hreg : IsRegular F D g'
      · obtain ⟨g, hg⟩ := hcorr g' hreg
        have hvalue := hpair'.character_eq hg (hΘA' ⟨g, hg.1⟩) (hΘB g')
        rw [hp₂ g g' hg, hp g g' hg, hvalue, star_mul', star_pow, star_neg, star_one]
        ring
      · rw [hp₂0 g' hreg, hp0 g' hreg, mul_zero]
  have hint : (∫ q, p₂ q ∂ν) = (-1) ^ (n - 1) * ∫ q, p q ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hrel)
  have hne : (∫ q, p₂ q ∂ν) ≠ 0 := by
    rw [hint]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hpne
  by_cases he : Nonempty (A.representation.Equiv A'.representation)
  · obtain ⟨e⟩ := he
    exact ⟨B, IsJacquetLanglandsPair.of_equiv e.symm (Representation.Equiv.refl _) hpair'⟩
  · simp only [he, ↓reduceIte] at hint₂
    exact absurd hint₂ hne

/-- The split coefficient formulas and inverse transfer imply the forward square-integrable
transfer statement. -/
theorem squareIntegrableTransferExistence_of_splitCoefficients
    (hOrb : EllipticOrbitalCoefficientStatement.{u, uV})
    (hTrace : EllipticCoefficientTraceStatement.{u, uV})
    (hInverse : UnitaryDivisionTransferExistenceStatement.{u, uV, uW}) :
    SquareIntegrableTransferExistenceStatement.{u, uV, uW} := by
  have hOrth := divisionEllipticOrthogonality_of_splitCoefficients hOrb hTrace
  exact squareIntegrableTransferExistence_of_inputs hInverse hOrth
    (divisionEllipticCompleteness_of_orthogonality hOrth)

end Langlands.JacquetLanglands
