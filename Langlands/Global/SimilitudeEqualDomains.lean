import Langlands.Global.SimilitudeBasisDomain

/-! # Equal finite domain masses suffice for the similitude comparison -/
noncomputable section
open MeasureTheory Set Langlands.QuotientIntegration
open scoped ENNReal NNReal
set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace

/-- A fundamental domain of prescribed finite measure for left translation. -/
def HasFiniteDomainMass {H : Type*} [Group H] [MeasurableSpace H]
    (Γ : Subgroup H) (μ : Measure H) (v : ℝ≥0∞) : Prop :=
  v ≠ ∞ ∧ ∃ D : Set H, IsFundamentalDomain Γ D μ ∧ μ D = v

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H]
  (Γ : Subgroup H) (hΓ : IsDiscrete (Γ : Set H)) (μ : Measure H) [μ.IsHaarMeasure] {v : ℝ≥0∞}

section
variable [SecondCountableTopology H]

include hΓ in
omit [LocallyCompactSpace H] in
theorem HasFiniteDomainMass.mass (h : HasFiniteDomainMass Γ μ v) :
    μ (fundamentalDomain Γ hΓ) = v := by
  let := countable_of_isDiscrete Γ hΓ
  obtain ⟨_,D,hD,hmass⟩ := h
  exact ((isFundamentalDomain Γ hΓ μ).measure_eq hD).trans hmass

include hΓ in
/-- A finite covolume makes the modular factor of every right translation one. -/
theorem HasFiniteDomainMass.rightInvariant (h : HasFiniteDomainMass Γ μ v) :
    μ.IsMulRightInvariant := by
  let := countable_of_isDiscrete Γ hΓ
  let D := fundamentalDomain Γ hΓ
  have hD : MeasurableSet D := measurableSet_fundamentalDomain Γ hΓ
  have hm : μ D = v := h.mass Γ hΓ μ
  have h0 : μ D ≠ 0 := (isFundamentalDomain Γ hΓ μ).measure_ne_zero (NeZero.ne _)
  have hf : μ D ≠ ∞ := hm.trans_ne h.1
  constructor
  intro g
  have hpre : IsFundamentalDomain Γ ((· * g) ⁻¹' D) μ := by
    refine IsFundamentalDomain.mk' (hD.preimage (measurable_mul_const g)).nullMeasurableSet ?_
    intro x
    change ∃! γ : Γ, (γ : H) * x * g ∈ D
    simp only [mul_assoc]
    exact fundamentalDomain_unique Γ hΓ (x * g)
  have heq : μ.map (· * g) D = 1 * μ D := by
    rw [Measure.map_apply (measurable_mul_const g) hD,
      hpre.measure_eq (isFundamentalDomain Γ hΓ μ), one_mul]
  rw [Langlands.ModularCharacter.map_mul_right_eq_smul μ g,
    Measure.coe_nnreal_smul_apply, ENNReal.mul_left_inj h0 hf] at heq
  rw [Langlands.ModularCharacter.map_mul_right_eq_smul μ g, ENNReal.coe_eq_one.mp heq, one_smul]

end

include hΓ in
theorem HasFiniteDomainMass.compatible [PolishSpace H]
    [m : MeasurableSpace (LeftQuotient Γ)] [bm : BorelSpace (LeftQuotient Γ)]
    (h : HasFiniteDomainMass Γ μ v) :
    ∃ ζ : Measure (LeftQuotient Γ), IsCompatible Γ μ Measure.count ζ ∧ ζ univ = v := by
  let : μ.IsMulRightInvariant := h.rightInvariant Γ hΓ μ
  have hB := discreteQuotientBorelSpace Γ hΓ
  have hm := bm.measurable_eq.trans hB.measurable_eq.symm
  subst m
  refine ⟨discreteQuotientMeasure Γ hΓ μ,
    discreteQuotientMeasure_isCompatible Γ hΓ μ (NeZero.ne _), ?_⟩
  rw [discreteQuotientMeasure, quotientMeasure_univ]
  exact h.mass Γ hΓ μ

end Langlands.Global.LeftCosetSpace

open MeasureTheory MeasureTheory.Measure Module NumberField Set
  Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Shimura
  Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
  Langlands.GroupScheme Langlands.QuotientIntegration
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

open scoped CategoryTheory.MonObj TensorProduct
attribute [local instance] finiteAdelicBorel
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open Langlands.Global.LeftCosetSpace
set_option maxHeartbeats 2000000 in
/-- The common mass may depend on the algebra, the involution and the products. -/
theorem unitarySimilitudeInnerTwistCovolume_of_equalDomains
    (hvol : ∀ (R : Type) [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] [IsSimpleRing R]
      (ρ : AlgebraInvolution ℚ R) (hρ : ρ.IsSecondKind) (u : Rˣ) (hu : ρ (u : R) = u)
      (L : Subring R), ρ.IsStableOrder L →
      ∀ m m', ρ.IsSpecialUnitaryBasisMeasure hρ L m →
        ρ.IsTwistSpecialUnitaryBasisMeasure hρ u hu L m' →
        ∃ v, HasFiniteDomainMass (rationalSubgroup _ _) m v ∧
          HasFiniteDomainMass (rationalSubgroup _ _) m' v) :
    UnitarySimilitudeInnerTwistCovolumeStatement := by
  apply unitarySimilitudeInnerTwistCovolume_of_fullSpecialUnitaryTrace
  intro R _ _ _ _ ρ hρ u hu L hL D hD
  let β := finBasis ℚ ρ.rationalSpecialUnitaryLie
  let β' := finBasis ℚ (ρ.hermitianTwist u hu).rationalSpecialUnitaryLie
  obtain ⟨ν, ν', hν, hν', h, h'⟩ := D.exists_basisFiniteProduct hL β β' hD
  obtain ⟨v,h₁,h₂⟩ := hvol R ρ hρ u hu L hL _ _ ⟨_,β,ν,hν,rfl⟩ ⟨_,β',ν',hν',rfl⟩
  let := hν.1
  let := hν'.1
  let := isHaarMeasure_specialUnitaryBasisProduct (finBasis ℚ R) (hσ := hρ) β ν
  let := isHaarMeasure_twistSpecialUnitaryBasisProduct (finBasis ℚ R) (hσ := hρ)
    (a := u) (ha := hu) β' ν'
  obtain ⟨ζ,hζ,hmass⟩ := h₁.compatible _ (isDiscrete_rationalSubgroup _ _) _
  obtain ⟨ζ',hζ',hmass'⟩ := h₂.compatible _ (isDiscrete_rationalSubgroup _ _) _
  rw [← h, ← h']
  exact ⟨ζ, ζ', hζ, hζ', hmass.trans hmass'.symm⟩

end Langlands.Shimura.AlgebraInvolution
