import Langlands.Shimura.PEL.HarrisAnalyticTraceExpansionStatement
import Langlands.Shimura.PEL.HarrisTemperedTraceDeterminationReduction
import Langlands.Representation.RealReductive.CharacterExpansionTraceStatement
import Langlands.Representation.RealReductive.BasicImaginaryTemperedStatement
import Langlands.Representation.RealReductive.InductionBasicStatement
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.InducedSplitCentralAction
import Langlands.Representation.RealReductive.CentralSplitExponent
import Langlands.Representation.RealReductive.HasTraceUniqueProof
import Langlands.Representation.RealReductive.ZeroReductiveProjection
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.Instances.HarrisSimilitudeConnectedRealPointsProof
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeBridgeProof
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeTempered

/-!
# The analytic trace expansion of the Harris similitude group from the general theory

`harrisAnalyticTraceExpansionReduction` derives `HarrisAnalyticTraceExpansionStatement D C`
from four Library propositions. Three of them are taken at the realization
`harrisSimilitude D C` of the similitude group as a linear real reductive group: the character
expansion in basic representations (`CharacterExpansionTraceStatement`), the tempered
decomposition of basic representations with imaginary exponent
(`BasicImaginaryTemperedStatement`) and the holomorphy of induced traces
(`InducedTraceHolomorphyStatement`). The fourth, `InductionBasicStatement.{w, w, h}`, has no
group argument. It quantifies over every linear real reductive group of inner type with algebra
and group in the universe `w`, and asserts unitarity of normalized induction at imaginary
exponents, induction in stages, admissibility and a uniform `K`-type multiplicity bound. The
proof uses only its admissibility clause, specialized to `harrisSimilitude D C`. Each basic
representation contributes one entire family of traces
(`exists_basicTraceFamily`), parametrized by the exponents that vanish on the central split Lie
algebra. With `harrisTemperedTraceDeterminationReduction` the same premises give
`HarrisTemperedTraceDeterminationStatement D C`
(`harrisTemperedTraceDetermination_of_generalTheory`).
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace
open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive

section CentreDecomposition

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- **The centre is `A_G · (Z ∩ ⁰G)`** for a group of inner type: by `G = ⁰G × A_G` a central
`z` is `m · exp H` with `m ∈ ⁰G` and `H` in the central split Lie algebra, and `m` is central
because `exp H` is. -/
theorem exists_exp_mul_of_mem_center (hR : R.IsInnerType) {z : G}
    (hz : z ∈ Subgroup.center G) :
    ∃ (H : R.lieSplitComponent) (z₁ : G), z₁ ∈ Subgroup.center G ∧ z₁ ∈ R.zeroGroup ∧
      z = R.exp H.val * z₁ := by
  obtain ⟨⟨m, a⟩, rfl⟩ := (R.zeroSplitEquiv hR).surjective z
  rw [R.zeroSplitEquiv_apply] at hz ⊢
  obtain ⟨X, hX, hXa⟩ := a.property
  have ha : (a : G) ∈ Subgroup.center G := R.splitComponent_le_center hR a.property
  refine ⟨⟨X, hX⟩, m, ?_, m.property, ?_⟩
  · have hm : (m : G) = ((m : G) * a) * (a : G)⁻¹ := by group
    rw [hm]
    exact Subgroup.mul_mem _ hz (Subgroup.inv_mem _ ha)
  · change (m : G) * a = R.exp X * m
    rw [hXa]
    exact (R.splitComponent_commute hR a m).symm

end CentreDecomposition

namespace Bridge

universe u v w h h'

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- An irreducible Hilbert representation of `G` admissible for the maximal compact subgroup of
the realization `harrisSimilitude D C` is isometrically a `RealRepresentation`: its space is
separable (`separableSpace_of_isTopologicallyIrreducible`), so the representation clause of the
bridge applies. -/
theorem exists_realRepresentation_of_isIrreducible (ρ : HilbertRepresentation.{w, h'} G)
    (hirr : ρ.IsIrreducible)
    (hadm : letI : Module.Finite ℚ A := D.finite_rat
      Langlands.Archimedean.IsAdmissible ρ.action (harrisSimilitude D C).maximalCompact) :
    ∃ (Q : RealRepresentation.{u, v, w, h} D C) (e : ρ.Space ≃ₗᵢ[ℂ] Q.Space),
      ∀ (g : G) (x : ρ.Space), e (ρ.action g x) = Q.action g (e x) := by
  let : Module.Finite ℚ A := D.finite_rat
  have := (harrisSimilitude D C).secondCountableTopology
  have hsep := separableSpace_of_isTopologicallyIrreducible ρ.continuous_action hirr
  exact (harrisSimilitudeBridge D C).2.2.2.2.1 ρ hsep hirr hadm

/-- A `RealRepresentation` with central character `χ⁻¹` is admissible for the maximal compact
subgroup of `harrisSimilitude D C` (the representation clause (i) of the bridge). -/
theorem isAdmissible_maximalCompact (P : RealRepresentation.{u, v, w, h} D C)
    {χ : Subgroup.center G →* ℂˣ} (hP : KottwitzReal.HasCentralCharacter σ P.linearAction χ⁻¹) :
    letI : Module.Finite ℚ A := D.finite_rat
    Langlands.Archimedean.IsAdmissible P.action (harrisSimilitude D C).maximalCompact := by
  let : Module.Finite ℚ A := D.finite_rat
  exact (harrisSimilitudeBridge.{u, v, w, h, h} D C).2.2.2.1 (harrisHilbertRepresentation D C P)
    ⟨(χ⁻¹).comp (Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C)),
      fun a x => hP (Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C) a) x⟩
    P.admissible

/-- A trace on `⁰G` of a Hilbert representation, for the pushforward of a measure on the
norm-one group, is a Harris trace of an isometric `RealRepresentation`. -/
theorem hasTrace_of_hasTraceOn (Q : RealRepresentation.{u, v, w, h} D C)
    {ρ : HilbertRepresentation.{w, h'} G} (e : ρ.Space ≃ₗᵢ[ℂ] Q.Space)
    (he : ∀ (g : G) (x : ρ.Space), e (ρ.action g x) = Q.action g (e x))
    (μ : Measure G₁) (f : G → ℂ) (c : ℂ)
    (hc : letI : Module.Finite ℚ A := D.finite_rat
      HasTraceOn ρ.action (harrisSimilitude D C).zeroGroup
        (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ) f c) :
    Q.HasTrace μ f c := by
  let : Module.Finite ℚ A := D.finite_rat
  exact (hasTraceOn_map_normOneZeroGroupEquiv_iff σ (D.realPositiveKottwitzHom C) Q.action μ f
    c).mp (hc.of_linearIsometryEquiv e he)

/-- **One basic family.** For basic data `(P, δ, ν)` of `harrisSimilitude D C` whose induced
representation has central character `χ⁻¹`, there are an entire family `t f` of traces on
`ℂ^k`, with `t f ν'` the trace of `f` on `π_{δ,ν}`, and at each imaginary point `i y` finitely
many tempered `RealRepresentation`s with central character `χ⁻¹` whose traces of a centrally
covariant `f` add up to `t f (i y)`. The parameter is `ν = ν₀ + L(ν')`, where `ν₀` is the part
of `ν` on the central split Lie algebra and `L` the coordinates of the trace-form orthogonal
complement (`centralSplitExponentMap`). -/
theorem exists_basicTraceFamily
    (hS83 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{w, w, h} (harrisSimilitude D C))
    (hS91 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      InducedTraceHolomorphyStatement.{w, w, h} (harrisSimilitude D C))
    (hS52 : InductionBasicStatement.{w, w, h})
    (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) [μ.IsHaarMeasure] :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ (P : ParabolicPair (harrisSimilitude D C))
      (δ : HilbertRepresentation.{w, h} P.zeroLeviSubgroup) (ν : P.ComplexDual),
      P.IsBasicData δ ν →
      RealReductive.HasCentralCharacter (harrisSimilitude D C)
        (linearRepresentation (P.normalizedInductionRep δ ν)) χ⁻¹ →
      ∃ (k : ℕ) (t : KottwitzReal.TestFunction σ χ → (Fin k → ℂ) → ℂ) (ν' : Fin k → ℂ),
        (∀ f : KottwitzReal.TestFunction σ χ,
          HasTraceOn (P.normalizedInductionRep δ ν) (harrisSimilitude D C).zeroGroup
            (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ) f.toFun
            (t f ν')) ∧
        (∀ f : KottwitzReal.TestFunction σ χ, Differentiable ℂ (t f)) ∧
        ∀ y : Fin k → ℝ, ∃ (r : ℕ) (Q : Fin r → RealRepresentation.{u, v, w, h} D C),
          (∀ i, KottwitzReal.HasCentralCharacter σ (Q i).linearAction χ⁻¹ ∧
            (Q i).IsTempered μ) ∧
          ∀ f : KottwitzReal.TestFunction σ χ, IsCentrallyCovariant D f →
            ∃ b : Fin r → ℂ, (∀ i, (Q i).HasTrace μ f.toFun (b i)) ∧
              t f (fun l => Complex.I * (y l : ℂ)) = ∑ i, b i := by
  let : Module.Finite ℚ A := D.finite_rat
  let : MeasurableSpace (⊤ : Subgroup G) := borel _
  have : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  intro P δ ν hbasic hcent
  have hμ'H : (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ).IsHaarMeasure :=
    isHaarMeasure_map_normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C) μ
  have hconn := harrisSimilitudeConnectedRealPoints D C
  have hR : (harrisSimilitude D C).IsInnerType :=
    connectedRealPointsInnerType _ _ (harrisSimilitude D C) hconn
  by_cases hnt : Nontrivial (P.normalizedInductionSpace δ ν)
  swap
  · have : Subsingleton (P.normalizedInductionSpace δ ν) :=
      not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨0, fun _ _ => 0, Fin.elim0, fun f => hasTraceOn_zero_of_subsingleton _ _ _ _,
      fun f => differentiable_const 0, fun y => ⟨0, Fin.elim0, fun i => i.elim0,
        fun f _ => ⟨Fin.elim0, fun i => i.elim0, by simp⟩⟩⟩
  -- the central character restricted to the split component, and its continuity
  have hχinv : Continuous (χ⁻¹ : Subgroup.center G →* ℂˣ) :=
    continuous_of_centralScalar (P.isContinuousRepresentation_normalizedInductionRep δ ν)
      (fun z x => hcent z x)
  have hχ : Continuous χ := by
    have hfun : (χ : Subgroup.center G → ℂˣ) = fun z => ((χ⁻¹ : Subgroup.center G →* ℂˣ) z)⁻¹ := by
      funext z
      simp
    rw [hfun]
    exact hχinv.inv
  have hχs : Continuous
      (χ.comp (Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C))) :=
    hχ.comp (continuous_induced_rng.mpr continuous_subtype_val)
  -- the part `ν₀` of `ν` along the central split Lie algebra matches `χ⁻¹` there
  have hν0 : ∀ H : (harrisSimilitude D C).lieSplitComponent,
      Complex.exp (P.centralSplitPart ν (P.centralSplitInclusion H)) =
        ((χ.comp (Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C)))
          ⟨(harrisSimilitude D C).exp H.val, ⟨H.val, H.property, rfl⟩⟩ : ℂ)⁻¹ := by
    intro H
    rw [P.centralSplitPart_centralSplitInclusion,
      ← P.centralCharacter_exp_lieSplitComponent δ ν hR hcent H, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val]
    rfl
  obtain ⟨-, h91⟩ := hS91 hR P δ hbasic.isIrreducible hbasic.isUnitary
  choose T hTdiff hTtr using fun f : KottwitzReal.TestFunction σ χ =>
    h91 _ hχs (P.centralSplitPart ν) hν0 _ hμ'H (harrisSimilitudeTestFunction D C f)
  refine ⟨P.centralSplitRank, fun f z => T f (P.centralSplitExponentCLM z),
    fun l => ν ((P.centralSplitBasis l : P.centralSplitOrthogonal) : P.splitPart), ?_,
    fun f => (hTdiff f).comp (P.centralSplitExponentCLM).differentiable, ?_⟩
  · intro f
    have heq : P.centralSplitPart ν + (P.centralSplitExponentCLM
        (fun l => ν ((P.centralSplitBasis l : P.centralSplitOrthogonal) : P.splitPart)) :
          P.ComplexDual) = ν := by
      rw [ParabolicPair.coe_centralSplitExponentCLM, ← ParabolicPair.eq_centralSplitPart_add]
    have key : ∀ {ν₁ ν₂ : P.ComplexDual}, ν₁ = ν₂ → ∀ {c : ℂ},
        HasTraceOn (P.normalizedInductionRep δ ν₁) (harrisSimilitude D C).zeroGroup
          (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ) f.toFun c →
        HasTraceOn (P.normalizedInductionRep δ ν₂) (harrisSimilitude D C).zeroGroup
          (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ) f.toFun c := by
      rintro _ _ rfl _ h
      exact h
    exact key heq (hTtr f _)
  intro y
  obtain ⟨η, hη⟩ : ∃ η : P.centralSplitAnnihilator,
      η = P.centralSplitExponentCLM (fun l => Complex.I * (y l : ℂ)) := ⟨_, rfl⟩
  have hη0 : ∀ H : (harrisSimilitude D C).lieSplitComponent,
      (η : P.ComplexDual) (P.centralSplitInclusion H) = 0 := fun H => η.2 H
  obtain ⟨-, -, ωZ', nσ, ρ, eρ, -, hρ, -, -, -, htrY⟩ :=
    hS83 hconn P δ (P.centralSplitPart ν + (η : P.ComplexDual)) hbasic (fun H hH => by
      change (P.centralSplitPart ν H + (η : P.ComplexDual) H).re = 0
      rw [P.centralSplitPart_eq_zero ν hH, zero_add, hη,
        ParabolicPair.coe_centralSplitExponentCLM]
      exact P.centralSplitExponentMap_I_mul_re y H)
  -- the admissibility clause of `InductionBasicStatement`, specialized to `harrisSimilitude D C`
  obtain ⟨-, -, h3⟩ := hS52 _ _ (harrisSimilitude D C) P hR
  obtain ⟨Cb, hCb⟩ := h3 δ hbasic.isUnitary hbasic.isIrreducible
  obtain ⟨hadmY, -⟩ := hCb (P.centralSplitPart ν + (η : P.ComplexDual))
  by_cases hgood : ∀ z, ωZ' z = χ⁻¹ z
  · -- the summands have central character `χ⁻¹`: they are the representations sought
    have hadm : ∀ i, Langlands.Archimedean.IsAdmissible (ρ i).action
        (harrisSimilitude D C).maximalCompact :=
      fun i => isAdmissible_of_linearIsometry (eρ i) (hρ i).2.2.2 hadmY
    have hex : ∀ i, ∃ (Q : RealRepresentation.{u, v, w, h} D C)
        (e : (ρ i).Space ≃ₗᵢ[ℂ] Q.Space),
        ∀ (g : G) (x : (ρ i).Space), e ((ρ i).action g x) = Q.action g (e x) :=
      fun i => exists_realRepresentation_of_isIrreducible D C (ρ i) (hρ i).1 (hadm i)
    choose Q eQ heQ using hex
    have hQc : ∀ i, KottwitzReal.HasCentralCharacter σ (Q i).linearAction χ⁻¹ := by
      intro i z y
      obtain ⟨x, rfl⟩ := (eQ i).surjective y
      change (Q i).action z (eQ i x) = _
      rw [← heQ i]
      have hz := (hρ i).2.2.1 z x
      change (ρ i).action z x = _ at hz
      change eQ i ((ρ i).action z x) = _
      rw [hz, hgood z, map_smul]
    refine ⟨nσ, Q, fun i => ⟨hQc i, ?_⟩, fun f _ => ?_⟩
    · obtain ⟨μi, hμi, htemp⟩ := (hρ i).2.1
      have h1 := (isTempered_iff_of_isHaarMeasure (hμ := hμi) (hμ' := hμ'H) μi
        (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ)).mp htemp
      have h2 := IsTempered.of_linearIsometryEquiv
        (π' := harrisHilbertRepresentation D C (Q i)) (eQ i) (heQ i) h1
      let ι : positiveRealScalars →* Subgroup.center G :=
        ((scalarPoint σ).codRestrict _ (fun r => (scalarCentral σ r).2)).comp
          positiveRealScalars.subtype
      exact (isTempered_map_normOneZeroGroupEquiv_iff D C (Q i) μ (ψ := (χ⁻¹).comp ι)
        (fun r x => hQc i (ι r) x)).mp h2
    · obtain ⟨ti, hti, hsum⟩ := htrY _ _ hμ'H (harrisSimilitudeTestFunction D C f)
      refine ⟨ti, fun i => hasTrace_of_hasTraceOn D C (Q i) (eQ i) (heQ i) μ f.toFun (ti i)
        (hti i), ?_⟩
      have := hasTraceUnique _ _ (harrisSimilitude D C) _ _ _ _ _ _ (hTtr f η) hsum
      rw [hη] at this
      exact this
  · -- a summand with another central character contributes nothing to covariant traces
    push Not at hgood
    obtain ⟨z, hz⟩ := hgood
    obtain ⟨H, z₁, hz₁c, hz₁G, hzeq⟩ := exists_exp_mul_of_mem_center hR z.2
    have hexpc : (harrisSimilitude D C).exp H.val ∈ Subgroup.center G :=
      (harrisSimilitude D C).splitComponent_le_center hR
        ((harrisSimilitude D C).exp_mem_splitComponent H.property)
    have hzc : z = ⟨_, hexpc⟩ * ⟨z₁, hz₁c⟩ := Subtype.ext hzeq
    refine ⟨0, Fin.elim0, fun i => i.elim0, fun f hf => ⟨Fin.elim0, fun i => i.elim0, ?_⟩⟩
    obtain ⟨ti, hti, hsum⟩ := htrY _ _ hμ'H (harrisSimilitudeTestFunction D C f)
    have hti0 : ∀ i, ti i = 0 := by
      intro i
      have hA : (ωZ' ⟨_, hexpc⟩ : ℂ) = ((χ⁻¹ : Subgroup.center G →* ℂˣ) ⟨_, hexpc⟩ : ℂ) := by
        obtain ⟨hntρ, -⟩ := (hρ i).1
        obtain ⟨x, hx⟩ := exists_ne (0 : (ρ i).Space)
        have h1 := smul_of_injective_intertwining (eρ i).toLinearMap (eρ i).injective
          (hρ i).2.2.2
          (fun y => P.normalizedInductionRep_exp_lieSplitComponent δ _ hR H y) x
        have h2 := (hρ i).2.2.1 ⟨_, hexpc⟩ x
        change (ρ i).action _ x = _ at h2
        rw [h1] at h2
        have h3 := smul_left_injective ℂ hx h2
        rw [← h3]
        change Complex.exp (P.centralSplitPart ν (P.centralSplitInclusion H) +
          (η : P.ComplexDual) (P.centralSplitInclusion H)) = _
        rw [hη0 H, add_zero, hν0 H, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
        rfl
      have hab : (χ ⟨z₁, hz₁c⟩ : ℂ) * (ωZ' ⟨z₁, hz₁c⟩ : ℂ) ≠ 1 := by
        intro h1
        apply hz
        rw [hzc, map_mul, map_mul]
        congr 1
        · exact Units.ext hA
        · apply Units.ext
          rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
          exact eq_inv_of_mul_eq_one_right h1
      exact (hti i).eq_zero_of_covariant (hμ := hμ'H.toIsMulLeftInvariant) ⟨z₁, hz₁G⟩ (fun g => hf ⟨z₁, hz₁c⟩ (g : G))
        (fun x => (hρ i).2.2.1 ⟨z₁, hz₁c⟩ x) hab
    have := hasTraceUnique _ _ (harrisSimilitude D C) _ _ _ _ _ _ (hTtr f η) hsum
    rw [hη, Finset.sum_eq_zero fun i _ => hti0 i] at this
    simpa using this

/-- **The analytic trace expansion from the general theory.** Four Library propositions imply
`HarrisAnalyticTraceExpansionStatement D C`. Three are taken at the realization
`harrisSimilitude D C`: the character expansion of an irreducible admissible representation in
basic representations (`CharacterExpansionTraceStatement`), the tempered decomposition of basic
representations at imaginary exponents (`BasicImaginaryTemperedStatement`) and the holomorphy
of induced traces (`InducedTraceHolomorphyStatement`). The fourth is the global
`InductionBasicStatement.{w, w, h}`. It quantifies over all linear real reductive groups of inner
type in these universes and asserts unitarity of normalized induction at imaginary exponents,
induction in stages, admissibility and a uniform `K`-type multiplicity bound. -/
def HarrisAnalyticTraceExpansionReductionStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  letI : MeasurableSpace (⊤ : Subgroup G) := borel _
  haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  CharacterExpansionTraceStatement.{w, w, h} (harrisSimilitude D C) →
    BasicImaginaryTemperedStatement.{w, w, h} (harrisSimilitude D C) →
    InducedTraceHolomorphyStatement.{w, w, h} (harrisSimilitude D C) →
    InductionBasicStatement.{w, w, h} →
    HarrisAnalyticTraceExpansionStatement.{u, v, w, h} D C

/-- Proof of `HarrisAnalyticTraceExpansionReductionStatement`: the representation is moved to
the Hilbert space universe of the character expansion, its trace is expanded in basic
representations, and each basic representation contributes the family of
`exists_basicTraceFamily`. -/
theorem harrisAnalyticTraceExpansionReduction :
    HarrisAnalyticTraceExpansionReductionStatement.{u, v, w, h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  let : MeasurableSpace (⊤ : Subgroup G) := borel _
  have : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  intro hS82 hS83 hS91 hS52 χ μ hμ P hP
  have hμ'H : (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ).IsHaarMeasure :=
    isHaarMeasure_map_normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C) μ
  have hconn := harrisSimilitudeConnectedRealPoints D C
  -- the same representation on a Hilbert space in the universe of the character expansion
  obtain ⟨P', e, he⟩ : ∃ (P' : RealRepresentation.{u, v, w, max w h} D C)
      (e : P.Space ≃ₗᵢ[ℂ] P'.Space),
      ∀ (g : G) (x : P.Space), e (P.action g x) = P'.action g (e x) :=
    exists_realRepresentation_of_isIrreducible D C (harrisHilbertRepresentation D C P)
      P.irreducible (isAdmissible_maximalCompact D C P hP)
  have hP' : KottwitzReal.HasCentralCharacter σ P'.linearAction χ⁻¹ := by
    intro z y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hz := hP z x
    change P.action z x = _ at hz
    change P'.action z (e x) = _
    rw [← he, hz, map_smul]
  have hadmLC : IsAdmissibleLC (harrisHilbertRepresentation D C P').action
      (harrisSimilitude D C).maximalCompact := by
    have hadm := isAdmissible_maximalCompact D C P' hP'
    intro d τ hτ
    have := hadm d τ hτ
    apply Submodule.finiteDimensional_of_le
      (S₂ := Langlands.Archimedean.intertwiners P'.action (harrisSimilitude D C).maximalCompact d τ)
    intro T hT k x
    exact hT k x
  obtain ⟨m, a, Pj, δ, νj, _, _, _, -, -, hj, -, -, hexp⟩ :=
    hS82 hconn (χ.comp (Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C))) χ⁻¹
      (harrisHilbertRepresentation D C P') P'.irreducible hadmLC (fun z x => hP' z x)
      (fun z hz => by rw [MonoidHom.inv_apply]; rfl)
  choose k t ν' htr hdiff himag using fun j =>
    exists_basicTraceFamily D C hS83 hS91 hS52 χ μ (Pj j) (δ j) (νj j) (hj j).1 (hj j).2.2.2
  refine ⟨m, k, a, t, ν', ?_, fun j f _ => hdiff j f, himag⟩
  intro f _ c hc
  obtain ⟨t₀, tj, ht₀, htj, hsum⟩ := hexp _ hμ'H (harrisSimilitudeTestFunction D C f)
  have hc' : HasTraceOn P'.action (harrisSimilitude D C).zeroGroup
      (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ) f.toFun c :=
    ((hasTraceOn_map_normOneZeroGroupEquiv_iff σ (D.realPositiveKottwitzHom C) P.action μ f.toFun
      c).mpr hc).of_linearIsometryEquiv e he
  have h1 : c = t₀ :=
    hasTraceUnique _ _ (harrisSimilitude D C) (harrisHilbertRepresentation D C P') _ _ _ _ _ hc'
      ht₀
  have h2 : ∀ j, tj j = t j f (ν' j) := fun j =>
    hasTraceUnique _ _ (harrisSimilitude D C) _ _ _ _ _ _ (htj j) (htr j f)
  rw [h1, hsum]
  simp only [h2, zsmul_eq_mul]

/-- **Tempered traces determine traces, from the general theory**: the four premises of
`HarrisAnalyticTraceExpansionReductionStatement` imply
`HarrisTemperedTraceDeterminationStatement D C`, by `harrisAnalyticTraceExpansionReduction`
followed by `harrisTemperedTraceDeterminationReduction`. -/
theorem harrisTemperedTraceDetermination_of_generalTheory :
    letI : Module.Finite ℚ A := D.finite_rat
    letI : MeasurableSpace (⊤ : Subgroup G) := borel _
    haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
    CharacterExpansionTraceStatement.{w, w, h} (harrisSimilitude D C) →
      BasicImaginaryTemperedStatement.{w, w, h} (harrisSimilitude D C) →
      InducedTraceHolomorphyStatement.{w, w, h} (harrisSimilitude D C) →
      InductionBasicStatement.{w, w, h} →
      HarrisTemperedTraceDeterminationStatement.{u, v, w, h} D C :=
  fun hS82 hS83 hS91 hS52 => harrisTemperedTraceDeterminationReduction D C
    (harrisAnalyticTraceExpansionReduction D C hS82 hS83 hS91 hS52)

end Bridge

end Langlands.RealReductive
