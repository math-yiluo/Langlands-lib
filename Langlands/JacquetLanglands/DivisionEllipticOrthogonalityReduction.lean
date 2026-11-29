import Langlands.BaseChange.EllipticCharacterOrthogonalityReduction
import Langlands.JacquetLanglands.DivisionEllipticOrthogonalityStatement
import Langlands.JacquetLanglands.MatchedEllipticMeasure
import Langlands.JacquetLanglands.TransportedEllipticCharacter
import Langlands.Representation.Finite.CentralCovariantProduct
import Mathlib.Algebra.GroupWithZero.Action.Center

/-! # Division elliptic orthogonality from split coefficient formulas -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.BaseChange Langlands.CentralSimple Langlands.FiniteRep Langlands.QuotientIntegration
open MeasureTheory Measure Set

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u uV

section Transport

variable {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] {n : ℕ}

omit [FiniteDimensional F D] in
private theorem exists_scalar_of_mem_division_center (z : Subgroup.center Dˣ) :
    ∃ a : Fˣ, Units.map (algebraMap F D : F →* D) a = (z : Dˣ) := by
  have hz : ((z : Dˣ) : D) ∈ Subalgebra.center F D := by
    change ((z : Dˣ) : D) ∈ Set.center D
    exact (Subgroup.centerUnitsEquivUnitsCenter D z).val.property
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff F).mp hz
  have ha₀ : a ≠ 0 := by
    rintro rfl
    simp at ha
  exact ⟨Units.mk0 a ha₀, Units.ext ha.symm⟩

open scoped Classical in
/-- Transport a function on the split regular elliptic elements and extend it by zero
    on the nonregular division units. -/
def zeroExtendedEllipticCharacter (hdeg : reducedDegree F D = n)
    (Θ : {g : GeneralLinear n F // IsRegularElliptic g} → ℂ) (g' : Dˣ) : ℂ :=
  if hg' : IsRegular F D g' then transportedEllipticCharacter hdeg Θ ⟨g', hg'⟩ else 0

private theorem isRegular_divisionScalar_mul_iff (a : Fˣ) (g' : Dˣ) :
    IsRegular F D (Units.map (algebraMap F D : F →* D) a * g') ↔ IsRegular F D g' := by
  refine ⟨fun h => ?_, fun h => h.scalar_mul a⟩
  have h' := h.scalar_mul a⁻¹
  simpa only [map_inv, inv_mul_cancel_left] using h'

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (GeneralLinear n F) V} {hAdm : IsAdmissible ρ}
  {Θ : {g : GeneralLinear n F // IsRegularElliptic g} → ℂ}
  (hdeg : reducedDegree F D = n) (hΘ : ∀ g, HasCharacterValue ρ hAdm g.val (Θ g))

include hΘ in
/-- The zero-extended character has the prescribed value on corresponding regular elements. -/
theorem zeroExtendedEllipticCharacter_eq {g : GeneralLinear n F} {g' : Dˣ}
    (h : Corresponds F D g g') :
    zeroExtendedEllipticCharacter hdeg Θ g' = Θ ⟨g, h.1⟩ := by
  rw [zeroExtendedEllipticCharacter, dite_eq_left h.2.1, transportedEllipticCharacter_eq hdeg hΘ h]

include hΘ in
/-- Conjugation leaves the extended character unchanged. -/
theorem zeroExtendedEllipticCharacter_conjugate (x g' : Dˣ) :
    zeroExtendedEllipticCharacter hdeg Θ (x⁻¹ * g' * x) = zeroExtendedEllipticCharacter hdeg Θ g' := by
  by_cases hg : IsRegular F D g'
  · simp only [zeroExtendedEllipticCharacter, dite_eq_left hg, dite_eq_left (hg.conjugate x)]
    exact transportedEllipticCharacter_conjugate hdeg hΘ ⟨g', hg⟩ x
  · have hxg : ¬ IsRegular F D (x⁻¹ * g' * x) := fun h => hg (by
      simpa [mul_assoc] using h.conjugate x⁻¹)
    simp only [zeroExtendedEllipticCharacter, dite_eq_right hxg, dite_eq_right hg]

variable [CharZero F]

include hΘ in
/-- The extended character has the same scalar covariance as the original character. -/
theorem zeroExtendedEllipticCharacter_scalar_mul (a : Fˣ) (c : ℂ)
    (hc : ∀ v, ρ (GeneralLinear.scalar a) v = c • v) (g' : Dˣ) :
    zeroExtendedEllipticCharacter hdeg Θ (Units.map (algebraMap F D : F →* D) a * g') =
      c * zeroExtendedEllipticCharacter hdeg Θ g' := by
  by_cases hg : IsRegular F D g'
  · simp only [zeroExtendedEllipticCharacter, dite_eq_left hg, dite_eq_left (hg.scalar_mul a)]
    exact transportedEllipticCharacter_scalar_mul hdeg hΘ ⟨g', hg⟩ a c hc
  · rw [zeroExtendedEllipticCharacter, dite_eq_right (mt (isRegular_divisionScalar_mul_iff a g').mp hg),
      zeroExtendedEllipticCharacter, dite_eq_right hg, mul_zero]

include hΘ in
/-- On the regular division locus the extended character is continuous. -/
theorem continuousOn_zeroExtendedEllipticCharacter [TopologicalSpace D] [IsModuleTopology F D] :
    ContinuousOn (zeroExtendedEllipticCharacter hdeg Θ) {g | IsRegular F D g} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (isLocallyConstant_transportedEllipticCharacter hdeg hΘ).continuous.congr
  intro g
  change transportedEllipticCharacter hdeg Θ g = zeroExtendedEllipticCharacter hdeg Θ g.val
  rw [zeroExtendedEllipticCharacter, dite_eq_left g.property]

end Transport

/-- The two split coefficient formulas imply elliptic orthogonality on the division
    central quotient through the normalized Weyl pairing. -/
theorem divisionEllipticOrthogonality_of_splitCoefficients
    (hE : EllipticOrbitalCoefficientStatement.{u, uV})
    (hS : EllipticCoefficientTraceStatement.{u, uV}) : DivisionEllipticOrthogonalityStatement.{u, uV} := by
  classical
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hdim
  let : T2Space (GeneralLinear n F) := generalLinear_t2Space F n
  let : LocallyCompactSpace (GeneralLinear n F) := generalLinear_locallyCompactSpace F n
  let : TotallyDisconnectedSpace (GeneralLinear n F) := generalLinear_totallyDisconnectedSpace F n
  let : SecondCountableTopology (GeneralLinear n F) := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let : IsTopologicalRing D := isTopologicalRing F D
  let G := GeneralLinear n F
  let Q := G ⧸ Subgroup.center G
  let Q' := Dˣ ⧸ Subgroup.center Dˣ
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace Q := centralQuotientMeasurableSpace F n
  let : BorelSpace Q := centralQuotientBorelSpace F n
  let : MeasurableSpace Dˣ := borel _
  let : BorelSpace Dˣ := ⟨rfl⟩
  let : MeasurableSpace Q' := borel Q'
  let : BorelSpace Q' := ⟨rfl⟩
  intro ν _ V W _ _ _ _ ρ π hρ hπ hirρ hirπ cρ cπ hc Θρ Θπ hΘρ hΘπ
  have hdeg : reducedDegree F D = n := by
    have h := (reducedNorm_degree_spec F D).2
    rw [hdim, ← pow_two] at h
    exact (Nat.pow_left_injective two_ne_zero h).symm
  have hn : 0 < n := hdeg ▸ reducedDegree_pos F D
  let μG : Measure G := Measure.haar
  let μ : Measure Q := windowMeasure F n μG
  let : μ.IsHaarMeasure := windowMeasure_isHaarMeasure F n hn μG
  let : μ.IsInvInvariant := centralQuotient_isInvInvariant F n μ
  obtain ⟨S, hreps⟩ := WeylTorus.exists_representativeSet F n
  choose μT hμT hμTR νT hνT using fun T : WeylTorus F n => T.exists_haar_compatible μG
  obtain ⟨_, hdecomp⟩ := windowMeasure_restrict_regularElliptic_eq_map hn μG hreps μT hμT hμTR νT hνT
  let μe : Measure Q := splitEllipticMeasure S (fun T => μT T.val)
  let : ∀ T : S, SFinite (T.val.ellipticOrbitMeasure (μT T.val)) := by
    intro T
    let := hμT T.val
    exact T.val.sFinite_ellipticOrbitMeasure _
  have : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hW : EllipticWeylIntegrationFor μ μe := by
    intro Φ hΦ
    exact integral_fubini_of_restrict_eq_map measurable_centralQuotientConj hdecomp hΦ
  let p : Q → ℂ := ellipticCharacterProduct cρ cπ hc Θρ Θπ hΘρ hΘπ
  have hsplit : Integrable p μe ∧ (∫ q, p q ∂μe) = if Nonempty (ρ.Equiv π) then 1 else 0 :=
    ellipticCharacterProduct_orthogonality_of_weyl hE hS F n hn μ μe hW
      ρ π hρ hπ hirρ hirπ cρ cπ hc Θρ Θπ hΘρ hΘπ
  let R : Set Dˣ := {g | IsRegular F D g}
  let θρ := zeroExtendedEllipticCharacter (D := D) hdeg Θρ
  let θπ := zeroExtendedEllipticCharacter (D := D) hdeg Θπ
  let a (z : Subgroup.center Dˣ) : Fˣ := (exists_scalar_of_mem_division_center (F := F) z).choose
  have ha (z : Subgroup.center Dˣ) : Units.map (algebraMap F D : F →* D) (a z) = (z : Dˣ) :=
    (exists_scalar_of_mem_division_center (F := F) z).choose_spec
  let ω (z : Subgroup.center Dˣ) : ℂ := cρ.character (GeneralLinear.scalarToCenter (a z))
  have hω (z : Subgroup.center Dˣ) : ‖ω z‖ = 1 := cρ.norm_eq_one _
  have hθρ (z : Subgroup.center Dˣ) (g : Dˣ) : θρ (z * g) = ω z * θρ g := by
    rw [← ha z]
    exact zeroExtendedEllipticCharacter_scalar_mul hdeg hΘρ (a z) (ω z)
      (cρ.acts (GeneralLinear.scalarToCenter (a z))) g
  have hθπ (z : Subgroup.center Dˣ) (g : Dˣ) : θπ (z * g) = ω z * θπ g := by
    rw [← ha z]
    apply zeroExtendedEllipticCharacter_scalar_mul hdeg hΘπ (a z) (ω z) _ g
    intro v
    change π ((GeneralLinear.scalarToCenter (a z) : Subgroup.center G) : G) v = _
    simpa only [ω, hc] using cπ.acts (GeneralLinear.scalarToCenter (a z)) v
  let p' := centralCovariantProduct ω hω θρ θπ hθρ hθπ
  have hzero (g : Dˣ) (hg : g ∉ R) : θρ g = 0 := dite_eq_right hg
  have hpm : Measurable p' := by
    have hs (z : Subgroup.center Dˣ) (g : Dˣ) : (z : Dˣ) * g ∈ R ↔ g ∈ R := by
      rw [← ha z]
      exact isRegular_divisionScalar_mul_iff (a z) g
    exact measurable_centralCovariantProduct (isOpen_regularDivisionUnits F D) hs
      (continuousOn_zeroExtendedEllipticCharacter hdeg hΘρ)
      (continuousOn_zeroExtendedEllipticCharacter hdeg hΘπ) hzero
  have hmatch' (g : G) (g' : Dˣ) (h : Corresponds F D g g') :
      p' (QuotientGroup.mk g') = Θρ ⟨g, h.1⟩ * star (Θπ ⟨g, h.1⟩) := by
    change θρ g' * star (θπ g') = _
    exact congrArg₂ (fun x y : ℂ => x * star y)
      (zeroExtendedEllipticCharacter_eq hdeg hΘρ h) (zeroExtendedEllipticCharacter_eq hdeg hΘπ h)
  have hmatch (g : G) (g' : Dˣ) (h : Corresponds F D g g') :
      p' (QuotientGroup.mk g') = p (QuotientGroup.mk g) := by
    rw [hmatch' g g' h, show p (QuotientGroup.mk g) = _ from
      ellipticCharacterProduct_mk cρ cπ hc Θρ Θπ hΘρ hΘπ g, dite_eq_left h.1]
  have hconj (x g : Dˣ) : p' (QuotientGroup.mk (x⁻¹ * g * x)) = p' (QuotientGroup.mk g) := by
    change θρ (x⁻¹ * g * x) * star (θπ (x⁻¹ * g * x)) = θρ g * star (θπ g)
    exact congrArg₂ (fun x y : ℂ => x * star y)
      (zeroExtendedEllipticCharacter_conjugate hdeg hΘρ x g)
      (zeroExtendedEllipticCharacter_conjugate hdeg hΘπ x g)
  have hzero' (g : Dˣ) (hg : ¬ IsRegular F D g) : p' (QuotientGroup.mk g) = 0 := by
    change θρ g * star (θπ g) = 0
    rw [hzero g hg, zero_mul]
  let : ∀ T : S, (μT T.val).IsHaarMeasure := fun T => hμT T.val
  obtain ⟨hint, hIntEq⟩ := integrable_integral_of_matchingElliptic hdim S hreps
    (fun T => μT T.val) ν (measurable_ellipticCharacterProduct cρ cπ hc Θρ Θπ hΘρ hΘπ)
    hpm hconj hmatch hzero' hsplit.1
  refine ⟨p', hmatch', hzero', hint, ?_⟩
  rw [hIntEq, hsplit.2]
  split_ifs <;> simp [Complex.real_smul]

end Langlands.JacquetLanglands
