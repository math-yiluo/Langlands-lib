import Langlands.Analysis.ContinuousCharacterReal
import Langlands.Shimura.PEL.HarrisKottwitzArchimedeanFactorReduction
import Langlands.Shimura.PEL.HarrisKottwitzCentreNormalization
import Langlands.Shimura.PEL.HarrisIrreducibleCoefficientFinite
import Langlands.Shimura.PEL.HarrisKottwitzNormOneRealRestriction
import Langlands.Shimura.PEL.HarrisKottwitzSplitCharacter

/-! # The norm-one packet for the Harris signatures

Restriction and scalar extension identify the packets at a fixed coefficient
character. The norm-one packet uses the matrix stabilizer, the restricted
dual infinitesimal character and the central character on the norm-one slice.
-/

open Algebra NumberField MeasureTheory
open scoped Classical InnerProductSpace ENNReal

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

section ScalarCharacter

variable {A : Type w} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  (σ : AlgebraInvolution ℚ A)

private theorem exists_hasDerivAt_positiveScalarCharacter
    (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) (hχ : Continuous χ) :
    ∃ s : ℂ, HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0 := by
  let ψ := positiveScalarCharacter σ χ
  have hexp : Continuous positiveRealScalarExp := by
    apply Continuous.subtype_mk
    rw [Units.continuous_iff]
    exact ⟨Real.continuous_exp, Real.continuous_exp.inv₀ Real.exp_ne_zero⟩
  have hadd (t u : ℝ) : positiveRealScalarExp (t + u) =
      positiveRealScalarExp t * positiveRealScalarExp u :=
    Subtype.ext (Units.ext (Real.exp_add t u))
  let φ (t : ℝ) : ℂ := ψ (positiveRealScalarExp t)
  have hφ : Continuous φ :=
    Units.continuous_val.comp ((continuous_positiveScalarCharacter σ hχ).comp hexp)
  obtain ⟨s, hs⟩ := ContinuousCharacterReal.exists_eq_exp hφ
    (by simp only [φ, positiveRealScalarExp_zero, _root_.map_one, Units.val_one])
    (fun t u => by simp only [φ, hadd, _root_.map_mul, Units.val_mul])
  change ∃ s : ℂ, HasDerivAt φ s 0
  rw [show φ = fun t : ℝ => Complex.exp (s * t) from funext hs]
  exact ⟨s, by simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul s).cexp⟩

end ScalarCharacter

/-- Changing the model of one action by a linear equivalence preserves a common
infinitesimal character. -/
theorem commonCharacter_conj_iff {𝔩 U V W : Type*}
    [LieRing 𝔩] [LieAlgebra ℂ 𝔩] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ U) (π : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V) (e : V ≃ₗ[ℂ] W) :
    HasCommonInfinitesimalCharacter τ (e.lieConj.toLieHom.comp π) ↔
      HasCommonInfinitesimalCharacter τ π := by
  let b := e.conjAlgEquiv ℂ
  have hLift :
      UniversalEnvelopingAlgebra.lift ℂ (e.lieConj.toLieHom.comp π) =
        b.toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ π) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change (UniversalEnvelopingAlgebra.lift ℂ (e.lieConj.toLieHom.comp π))
      (UniversalEnvelopingAlgebra.ι ℂ X) =
        b ((UniversalEnvelopingAlgebra.lift ℂ π) (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  constructor
  · intro h z
    obtain ⟨c, hc, hπ⟩ := h z
    refine ⟨c, hc, b.injective ?_⟩
    simpa only [hLift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_smul, _root_.map_one] using hπ
  · intro h z
    obtain ⟨c, hc, hπ⟩ := h z
    refine ⟨c, hc, ?_⟩
    rw [hLift]
    change b (UniversalEnvelopingAlgebra.lift ℂ π z) = c • 1
    rw [hπ, map_smul, _root_.map_one]

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "inc" => normOneLieInclusion D C

variable {D C}
  {hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished}

namespace NormOneRealRepresentation

/-- The finite vectors for the signature unitary matrix stabilizer. -/
abbrev finitePart (R : NormOneRealRepresentation.{u,v,w,h} D C hr) :=
  (FiniteVectors.subrepresentation (harrisNormOneCompactAction D C R.action)).toSubmodule

/-- The norm-one realization is unitary and has square-integrable
coefficients on its stabilizer-finite vectors. -/
def IsDiscreteSeries (R : NormOneRealRepresentation.{u,v,w,h} D C hr) (μ : Measure G₁) : Prop :=
  (∀ (g : G₁) (x y : R.Space), ⟪R.action g x, R.action g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
    ∀ x y : R.finitePart, MemLp (fun g : G₁ => ⟪(x : R.Space), R.action g (y : R.Space)⟫_ℂ) 2 μ

/-- The action of the intersection of the real centre with the norm-one group. -/
def HasRestrictedCentralCharacter (R : NormOneRealRepresentation.{u,v,w,h} D C hr)
    (χ : Subgroup.center G →* ℂˣ) : Prop :=
  ∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ) (x : R.Space),
    R.action ⟨z.val, hz⟩ x = (χ z : ℂ) • x

/-- Bounded equivalence of Hilbert realizations for the norm-one action. -/
def IsEquivalent (R S : NormOneRealRepresentation.{u,v,w,h} D C hr) : Prop :=
  ∃ e : R.Space ≃L[ℂ] S.Space, ∀ g x, e (R.action g x) = S.action g (e x)

theorem isEquivalent_equivalence :
    Equivalence (IsEquivalent.{u,v,w,h} (D := D) (C := C) (hr := hr)) := by
  refine ⟨fun R => ⟨ContinuousLinearEquiv.refl ℂ R.Space, fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro R S ⟨e, he⟩
    refine ⟨e.symm, fun g x => e.injective ?_⟩
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  · rintro R S T ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e.trans f, fun g x => ?_⟩
    change f (e (R.action g x)) = T.action g (f (e x))
    rw [he, hf]

end NormOneRealRepresentation

private theorem finitePart_restrictNormOne
    (P : RealRepresentation.{u,v,w,h} D C) (χ : Subgroup.center G →* ℂˣ)
    (hχ : Continuous χ) (hP : HasCentralCharacter σ P.linearAction χ) :
    (P.restrictNormOne hr χ hχ hP).finitePart = P.finitePart.toSubmodule := by
  have h := finitePart_extendNormOneAction D C χ P.restrictNormOneAction
    (Nat.zero_lt_of_lt D.rank_gt_one)
  change (FiniteVectors.subrepresentation
    ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
      (extendNormOneAction σ χ P.restrictNormOneAction)).comp
        (D.archimedeanCentralizer C).subtype)).toSubmodule =
    (P.restrictNormOne hr χ hχ hP).finitePart at h
  rw [extendNormOneAction_eq σ P.action hP] at h
  exact h.symm

private theorem finitePart_extend
    (R : NormOneRealRepresentation.{u,v,w,h} D C hr)
    (χ : Subgroup.center G →* ℂˣ) (s : ℂ) (hχ : Continuous χ)
    (hs : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0) :
    (R.extend χ s hχ hs).finitePart.toSubmodule = R.finitePart :=
  finitePart_extendNormOneAction D C χ R.action (Nat.zero_lt_of_lt D.rank_gt_one)

variable (D C)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The packet tests on the norm-one group at the inverse coefficient central
character and the restricted dual infinitesimal character. -/
def IsNormOnePacketMember (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ)
    (R : NormOneRealRepresentation.{u,v,w,h} D C hr) : Prop :=
  R.IsDiscreteSeries μ ∧ R.HasRestrictedCentralCharacter χ⁻¹ ∧
    HasCommonInfinitesimalCharacter ((coefficientDualLie D ρ).comp inc) R.lie

variable {D C}

set_option backward.isDefEq.respectTransparency false in
private theorem restrictNormOne_isPacketMember
    (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ)
    (hirr : IsIrreducibleCoefficient D ρ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (hc : Continuous χ⁻¹) (P : RealRepresentation.{u,v,w,h} D C)
    (hP : IsPacketMember D C ρ μ χ P) :
    IsNormOnePacketMember D C ρ μ χ (P.restrictNormOne hr χ⁻¹ hc hP.2.1) := by
  let R := P.restrictNormOne hr χ⁻¹ hc hP.2.1
  let S : Submodule ℂ P.Space := R.finitePart
  let T : Submodule ℂ P.Space := P.finitePart.toSubmodule
  have hS : S = T := finitePart_restrictNormOne P χ⁻¹ hc hP.2.1
  let e : S ≃ₗ[ℂ] T := LinearEquiv.ofEq S T hS
  refine ⟨⟨hP.1.1, ?_⟩, fun z _ x => hP.2.1 z x, ?_⟩
  · change ∀ x y : S, MemLp (fun g : G₁ => ⟪x.val, P.action g.val y.val⟫_ℂ) 2 μ
    rw [hS]
    exact hP.1.2
  · have hLie : R.lie = e.symm.lieConj.toLieHom.comp (P.lie.comp inc) := rfl
    change HasCommonInfinitesimalCharacter ((coefficientDualLie D ρ).comp inc) R.lie
    rw [hLie, commonCharacter_conj_iff]
    exact (hasDualInfinitesimalCharacter_iff_normOne_of_centralCharacter D C ρ χ P hirr
      hχ hP.2.1).mp hP.2.2

private theorem extendNormOneLieAction_inclusion {V : Type h}
    [AddCommGroup V] [Module ℂ V] (s : ℂ)
    (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (Y : HarrisUnitaryLieAlgebra n I) :
    extendNormOneLieAction D C s π (inc Y) = π Y := by
  let φ := D.complexLieChartEquiv C
  change π (normOneLieProjection D C (inc Y)) +
    ((φ (φ.symm (harrisUnitaryLieInclusion n I Y))).factor / 2 * s) • 1 = π Y
  rw [normOneLieProjection_inclusion, LieEquiv.apply_symm_apply]
  change π Y + ((0 : ℂ) / 2 * s) • 1 = π Y
  rw [zero_div, zero_mul, zero_smul, add_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem extendNormOne_isPacketMember
    (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ)
    (hirr : IsIrreducibleCoefficient D ρ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (hc : Continuous χ⁻¹) (R : NormOneRealRepresentation.{u,v,w,h} D C hr)
    (hR : IsNormOnePacketMember D C ρ μ χ R) (s : ℂ)
    (hs : HasDerivAt (fun t => (χ⁻¹ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0) :
    IsPacketMember D C ρ μ χ (R.extend χ⁻¹ s hc hs) := by
  let P := R.extend χ⁻¹ s hc hs
  let S : Submodule ℂ R.Space := P.finitePart.toSubmodule
  let T : Submodule ℂ R.Space := R.finitePart
  have hS : S = T := finitePart_extend R χ⁻¹ s hc hs
  let e : S ≃ₗ[ℂ] T := LinearEquiv.ofEq S T hS
  have hZ : HasCentralCharacter σ P.linearAction χ⁻¹ :=
    (hasCentralCharacter_extendNormOneAction_iff σ χ⁻¹ R.action).mpr hR.2.1
  have hact (g : G₁) : P.action g.val = R.action g :=
    extendNormOneAction_apply_normOne σ χ⁻¹ R.action g
  refine ⟨⟨?_, ?_⟩, hZ, ?_⟩
  · intro g x y
    change ⟪P.action g.val x, P.action g.val y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [hact]
    exact hR.1.1 g x y
  · change ∀ x y : S, MemLp (fun g : G₁ => ⟪x.val, P.action g.val y.val⟫_ℂ) 2 μ
    simp_rw [hact]
    rw [hS]
    exact hR.1.2
  · apply (hasDualInfinitesimalCharacter_iff_normOne_of_centralCharacter D C ρ χ P hirr hχ hZ).mpr
    have hLie : P.lie.comp inc = e.symm.lieConj.toLieHom.comp R.lie := by
      apply LieHom.ext
      intro Y
      change e.symm.lieConj (extendNormOneLieAction D C s R.lie (inc Y)) = e.symm.lieConj (R.lie Y)
      rw [extendNormOneLieAction_inclusion]
    rw [hLie, commonCharacter_conj_iff]
    exact hR.2.2

variable (D C)

private def normOnePacketSetoid (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ) :
    Setoid {R : NormOneRealRepresentation.{u,v,w,h} D C hr // IsNormOnePacketMember D C ρ μ χ R} :=
  Setoid.comap Subtype.val
    ⟨NormOneRealRepresentation.IsEquivalent, NormOneRealRepresentation.isEquivalent_equivalence⟩

/-- Bounded equivalence classes of members of the norm-one packet. -/
abbrev HarrisNormOnePacketClasses (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ) :=
  Quotient (normOnePacketSetoid.{u,v,w,a,h} D C ρ hr μ χ)

/-- At an irreducible coefficient character, the full and norm-one packet
classes are in bijection by restriction. -/
def HarrisNormOnePacketComparisonStatement : Prop :=
  ∀ (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) (μ : Measure G₁)
    (χ : Subgroup.center G →* ℂˣ),
    IsIrreducibleCoefficient D ρ →
    HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
    Nonempty (HarrisPacketClasses.{u,v,w,a,h} D C ρ μ χ ≃
      HarrisNormOnePacketClasses.{u,v,w,a,h} D C ρ hr μ χ)

set_option maxHeartbeats 800000 in
theorem harrisNormOnePacketComparison : HarrisNormOnePacketComparisonStatement.{u,v,w,a,h} D C ρ := by
  intro hr μ χ hirr hχ
  let : Module.Finite ℚ A := D.finite_rat
  let : FiniteDimensional L W := harrisIrreducibleCoefficientFinite D ρ hirr
  have hc : Continuous χ⁻¹ := (continuous_coefficientCharacter D ρ hirr χ hχ).inv
  obtain ⟨s, hs⟩ := exists_hasDerivAt_positiveScalarCharacter σ χ⁻¹ hc
  let Full := {P : RealRepresentation.{u,v,w,h} D C // IsPacketMember D C ρ μ χ P}
  let NormOne := {R : NormOneRealRepresentation.{u,v,w,h} D C hr //
    IsNormOnePacketMember D C ρ μ χ R}
  let restrict : Full → NormOne := fun P =>
    ⟨P.val.restrictNormOne hr χ⁻¹ hc P.property.2.1,
      restrictNormOne_isPacketMember ρ μ χ hirr hχ hc P.val P.property⟩
  have hrestrict (P Q : Full) :
      (restrict P).val.IsEquivalent (restrict Q).val ↔ P.val.IsEquivalent Q.val :=
    (RealRepresentation.isEquivalent_iff_on_normOne P.property.2.1 Q.property.2.1).symm
  let f : HarrisPacketClasses.{u,v,w,a,h} D C ρ μ χ →
      HarrisNormOnePacketClasses.{u,v,w,a,h} D C ρ hr μ χ :=
    Quotient.map restrict fun P Q h => (hrestrict P Q).mpr h
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro P Q h
    exact Quotient.sound ((hrestrict P Q).mp (Quotient.exact h))
  · intro q
    refine Quotient.inductionOn q ?_
    intro R
    let P := R.val.extend χ⁻¹ s hc hs
    have hP : IsPacketMember D C ρ μ χ P :=
      extendNormOne_isPacketMember ρ μ χ hirr hχ hc R.val R.property s hs
    refine ⟨Quotient.mk _ ⟨P, hP⟩, Quotient.sound ?_⟩
    change (P.restrictNormOne hr χ⁻¹ hc hP.2.1).IsEquivalent R.val
    refine ⟨ContinuousLinearEquiv.refl ℂ R.val.Space, fun g x => ?_⟩
    change P.action g.val x = R.val.action g x
    exact congrArg (fun T : R.val.Space →L[ℂ] R.val.Space => T x)
      (extendNormOneAction_apply_normOne σ χ⁻¹ R.val.action g)

end Langlands.Shimura.KottwitzReal
