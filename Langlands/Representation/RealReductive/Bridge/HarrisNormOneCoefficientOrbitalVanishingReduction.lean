import Langlands.Representation.RealReductive.CartanSubgroupRankOneProof
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityRankOneStatement
import Langlands.Representation.RealReductive.IsometricEquivalence
import Langlands.Representation.RealReductive.Instances.HarrisSimilitudeConnectedRealPointsProof
import Langlands.Representation.RealReductive.Instances.HarrisSimilitudeSplitRankOneProof
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeRepresentationBridgeProof
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeDiscreteSeriesProof
import Langlands.Representation.RealReductive.Bridge.HarrisCoefficientOrbitalLinearity
import Langlands.Representation.RealReductive.Bridge.HarrisRegularCharacterExtension
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeIrreducibleAdmissible
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeTempered
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCoefficientOrbitalVanishingReductionStatement
import Langlands.Shimura.PEL.HarrisLeftFiniteCentralAverage
import Langlands.Shimura.PEL.HarrisNormOneCoefficientOrbitalVanishing
import Langlands.Shimura.PEL.HarrisNormOneTemperedGeometry

/-!
# Orbital vanishing for a Harris coefficient plus tests from the linear statement

The Harris statement `HarrisNormOneCoefficientOrbitalVanishingStatement` follows from the
regular orbital density statement for discrete-series coefficients in split rank at most one,
`DiscreteSeriesCoefficientOrbitalDensityRankOneStatement`, applied to `harrisSimilitude D C`;
that statement is the one hypothesis of the reduction. Its split-rank condition is discharged by
the theorem `harrisSimilitudeSplitRankOne`. The reduction also uses part (c) of
`CartanSubgroupRankOneStatement` (the regular set is open and conull), through its proof
`cartanSubgroupRankOneStatement`, which applies because `harrisSimilitude D C` satisfies
`IsConnectedRealPoints` and has split rank at most one. Clause (ii) of
`HarrisSimilitudeRepresentationBridge`, a comparison of representations between the two
settings, is used through its proof
`harrisSimilitudeRepresentationBridge`, and the comparison of the discrete-series conditions on
the two slices, `HarrisSimilitudeDiscreteSeriesStatement`, through its proof
`isDiscreteSeries_map_normOneZeroGroupEquiv_iff`.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace
open Langlands.Shimura Langlands.Shimura.KottwitzReal

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option quotPrecheck false

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "R" => harrisSimilitude D C
local notation "e₁" => normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)

/-- The restriction `χ_A` of a central character to the split component. -/
abbrev harrisSplitRestriction (χ : Subgroup.center G →* ℂˣ) :
    letI : Module.Finite ℚ A := D.finite_rat
    (R).splitComponent →* ℂˣ :=
  letI : Module.Finite ℚ A := D.finite_rat
  χ.comp (Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C))

/-- The central elements of `⁰G`. -/
abbrev harrisCentralZeroGroup :
    letI : Module.Finite ℚ A := D.finite_rat
    Subgroup (R).zeroGroup :=
  letI : Module.Finite ℚ A := D.finite_rat
  (Subgroup.center G).comap (R).zeroGroup.subtype

/-- The restriction `κ` of a central character to the central elements of `⁰G`. -/
abbrev harrisCentralZeroCharacter (χ : Subgroup.center G →* ℂˣ) :
    letI : Module.Finite ℚ A := D.finite_rat
    harrisCentralZeroGroup D C →* ℂˣ :=
  letI : Module.Finite ℚ A := D.finite_rat
  χ.comp (MonoidHom.codRestrict ((R).zeroGroup.subtype.comp (harrisCentralZeroGroup D C).subtype)
    (Subgroup.center G) fun z => z.2)

/-- The central elements of `⁰G` form a compact group: they correspond to the centre of the
norm-one group. -/
theorem isCompact_harrisCentralZeroGroup :
    letI : Module.Finite ℚ A := D.finite_rat
    IsCompact (harrisCentralZeroGroup D C : Set (R).zeroGroup) := by
  let : Module.Finite ℚ A := D.finite_rat
  have hset : (harrisCentralZeroGroup D C : Set (R).zeroGroup) =
      e₁ '' (Subgroup.center G₁ : Set G₁) := by
    ext z
    constructor
    · intro hz
      refine ⟨(e₁).symm z, (mem_center_normOne_iff σ _).mpr hz, ?_⟩
      exact (e₁).apply_symm_apply z
    · rintro ⟨g, hg, rfl⟩
      exact (mem_center_normOne_iff σ g).mp hg
  rw [hset]
  exact (isCompact_center_normOne D C).image (e₁).continuous

/-- A representation on which the split component acts by `χ_A⁻¹` and the central elements
of `⁰G` act by `κ⁻¹` has central character `χ⁻¹`. -/
theorem action_center_of_split_zero (χ : Subgroup.center G →* ℂˣ)
    (τ : HilbertRepresentation.{w, h} G)
    (hA : letI : Module.Finite ℚ A := D.finite_rat
      ∀ (a : (R).splitComponent) (y : τ.Space),
        τ.action (a : G) y = (harrisSplitRestriction D C χ a : ℂ)⁻¹ • y)
    (hZ : letI : Module.Finite ℚ A := D.finite_rat
      ∀ (z : harrisCentralZeroGroup D C) (y : τ.Space),
        τ.action ((z : (R).zeroGroup) : G) y = (harrisCentralZeroCharacter D C χ z : ℂ)⁻¹ • y)
    (z : Subgroup.center G) (y : τ.Space) :
    τ.action z.val y = (χ z : ℂ)⁻¹ • y := by
  let : Module.Finite ℚ A := D.finite_rat
  have hnz := normalized_mem_center z.property
  let nz : harrisCentralZeroGroup D C :=
    ⟨⟨(normalized σ z.val).val, normalized_mem_zeroGroup D C z.val⟩, hnz⟩
  have hsplit : harrisSplitRestriction D C χ (harrisSplitPart D C z.val) =
      χ (scalarCentral σ (scale σ z.val)) := rfl
  have hzero : harrisCentralZeroCharacter D C χ nz =
      χ ⟨(normalized σ z.val).val, hnz⟩ := rfl
  have hχz : (χ z : ℂ) = (χ (scalarCentral σ (scale σ z.val)) : ℂ) *
      (χ ⟨(normalized σ z.val).val, hnz⟩ : ℂ) := by
    conv_lhs => rw [center_eq_scalarCentral_mul_normalized z]
    rw [map_mul, Units.val_mul]
  conv_lhs => rw [← harrisSplitPart_mul_normalized D C z.val]
  rw [map_mul]
  change τ.action (harrisSplitPart D C z.val : G)
    (τ.action ((nz : (R).zeroGroup) : G) y) = _
  rw [hZ nz y, ContinuousLinearMap.map_smul, hA, hsplit, hzero, smul_smul, hχz, mul_inv, mul_comm]

omit [IsScalarTower E F A] in
/-- The real scalars, as central points of `G`. -/
def harrisScalarCentralHom : ℝˣ →* Subgroup.center G where
  toFun := scalarCentral σ
  map_one' := scalarCentral_one
  map_mul' := scalarCentral_mul

omit [IsScalarTower E F A] in
/-- The character of the positive real scalars by which a representation of central
character `χ⁻¹` acts. -/
def harrisPositiveScalarInverseCharacter (χ : Subgroup.center G →* ℂˣ) :
    positiveRealScalars →* ℂˣ :=
  χ⁻¹.comp ((harrisScalarCentralHom D).comp positiveRealScalars.subtype)

/-- A representation of central character `χ⁻¹` acts on the positive real scalars by
`harrisPositiveScalarInverseCharacter D χ`. -/
theorem action_scalarPoint_eq_positiveScalarInverseCharacter {χ : Subgroup.center G →* ℂˣ}
    (P : RealRepresentation.{u,v,w,h} D C)
    (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ⁻¹)
    (r : positiveRealScalars) (y : P.Space) :
    P.action (scalarPoint σ r.val) y = (harrisPositiveScalarInverseCharacter D χ r : ℂ) • y :=
  hχ (scalarCentral σ r.val) y

/-- A representation of central character `χ⁻¹` acts on each central point `z` by the scalar
`χ(z)⁻¹`. -/
theorem action_center_of_hasCentralCharacter {χ : Subgroup.center G →* ℂˣ}
    (P : RealRepresentation.{u,v,w,h} D C)
    (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ⁻¹)
    (z : Subgroup.center G) (y : P.Space) :
    P.action z.val y = (χ z : ℂ)⁻¹ • y := by
  have := hχ z y
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val] at this
  exact this

/-- Conversely, if every central point `z` acts by `χ(z)⁻¹`, the central character is `χ⁻¹`. -/
theorem hasCentralCharacter_of_action_center {χ : Subgroup.center G →* ℂˣ}
    (P : RealRepresentation.{u,v,w,h} D C)
    (hP : ∀ (z : Subgroup.center G) (y : P.Space), P.action z.val y = (χ z : ℂ)⁻¹ • y) :
    KottwitzReal.HasCentralCharacter σ P.linearAction χ⁻¹ := by
  intro z y
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  exact hP z y

/-- **Linearity of the pairing.** If `t ∫ B Θ + ∑ a_i ∫ F_i Θ = 0`, each `F_i Θ` being
integrable, then `∫ (∑ a_i F_i + t B) Θ = 0`. When `B Θ` is not integrable and `t ≠ 0`, the
integrand is not integrable and its Bochner integral is zero by convention. -/
theorem integral_finsupp_add_mul_eq_zero {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (a : ι →₀ ℂ) (F : ι → X → ℂ) (B Θ : X → ℂ) (t : ℂ)
    (hF : ∀ i, Integrable (fun g => F i g * Θ g) ν)
    (hzero : t * (∫ g, B g * Θ g ∂ν) + a.sum (fun i s => s * ∫ g, F i g * Θ g ∂ν) = 0) :
    ∫ g, ((a.sum fun i s => s * F i g) + t * B g) * Θ g ∂ν = 0 := by
  have hexp : (fun g => ((a.sum fun i s => s * F i g) + t * B g) * Θ g) =
      fun g => (∑ i ∈ a.support, a i * (F i g * Θ g)) + t * (B g * Θ g) := by
    funext g
    simp only [Finsupp.sum, add_mul, Finset.sum_mul, mul_assoc]
  have hφint : Integrable (fun g => ∑ i ∈ a.support, a i * (F i g * Θ g)) ν :=
    integrable_finsetSum _ fun i _ => (hF i).const_mul _
  have hφval : ∫ g, ∑ i ∈ a.support, a i * (F i g * Θ g) ∂ν =
      a.sum (fun i s => s * ∫ g, F i g * Θ g ∂ν) := by
    rw [integral_finsetSum _ fun i _ => (hF i).const_mul _]
    simp only [Finsupp.sum, integral_const_mul]
  rw [hexp]
  by_cases hB : Integrable (fun g => B g * Θ g) ν
  · rw [integral_add hφint (hB.const_mul t), hφval, integral_const_mul, add_comm]
    exact hzero
  · by_cases ht : t = 0
    · subst ht
      simp only [zero_mul, add_zero]
      rw [hφval]
      rwa [zero_mul, zero_add] at hzero
    · rw [integral_undef]
      intro hI
      apply hB
      refine ((hI.sub hφint).const_mul t⁻¹).congr (Filter.Eventually.of_forall fun g => ?_)
      simp only [Pi.sub_apply, add_sub_cancel_left]
      rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]

/-- **Orbital vanishing for a Harris coefficient plus tests, from the linear statement.** The
regular orbital density statement for discrete-series coefficients in split rank at most one,
on `harrisSimilitude D C`, implies `HarrisNormOneCoefficientOrbitalVanishingStatement D C`; its
split-rank condition holds by the theorem `harrisSimilitudeSplitRankOne`. Part (c) of the theorem
`cartanSubgroupRankOneStatement` (the regular set is open and conull) applies because
`harrisSimilitude D C` satisfies `IsConnectedRealPoints` and has split rank at most one.
Clause (ii) of
the theorem `harrisSimilitudeRepresentationBridge` (every separable irreducible Hilbert
representation admissible for `K` is isometrically equivalent to a `RealRepresentation`) moves
representations between the two settings, and the discrete-series conditions on the two slices
are compared by the theorem `isDiscreteSeries_map_normOneZeroGroupEquiv_iff`. -/
theorem harrisNormOneCoefficientOrbitalVanishing_of_density
    (hS : letI : Module.Finite ℚ A := D.finite_rat
      DiscreteSeriesCoefficientOrbitalDensityRankOneStatement.{w, w, h, h} (R)) :
    HarrisNormOneCoefficientOrbitalVanishingStatement.{u, v, w, h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  have hRep := (harrisSimilitudeRepresentationBridge.{u, v, w, h, h} D C).2.1
  intro χ μ hμ P₀ x d hds hχ hx b t a hvan γ hγ c O
  let eM := (e₁).toHomeomorph.toMeasurableEquiv
  let μ' : Measure (R).zeroGroup := Measure.map e₁ μ
  have hμ' : μ'.IsHaarMeasure := isHaarMeasure_map_normOneZeroGroupEquiv _ _ μ
  have hconn : (R).IsConnectedRealPoints := harrisSimilitudeConnectedRealPoints D C
  -- the characters
  have hχc : Continuous χ := RealRepresentation.continuous_centralCharacter D C P₀ hχ
  have hχs : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ) :=
    Units.continuous_val.comp (hχc.comp ((continuous_scalarPoint σ).subtype_mk _))
  let χA := harrisSplitRestriction D C χ
  have hχA : Continuous χA := hχc.comp (continuous_subtype_val.subtype_mk _)
  let κ := harrisCentralZeroCharacter D C χ
  have hκ : Continuous κ :=
    hχc.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  -- the discrete series `P₀` on `harrisSimilitude D C`
  let π := harrisHilbertRepresentation D C P₀
  have hψ₀ := action_scalarPoint_eq_positiveScalarInverseCharacter D C P₀ hχ
  have hπds : IsDiscreteSeries (R) π μ' :=
    (isDiscreteSeries_map_normOneZeroGroupEquiv_iff D C P₀ μ hψ₀).mpr hds
  have hπirr : π.IsIrreducible := P₀.irreducible
  have hπc := action_center_of_hasCentralCharacter D C P₀ hχ
  have hπA : ∀ (a : (R).splitComponent) (y : π.Space),
      π.action (a : G) y = (χA a : ℂ)⁻¹ • y := fun a y =>
    hπc (Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C) a) y
  have hπZ : ∀ (z : harrisCentralZeroGroup D C) (y : π.Space),
      π.action ((z : (R).zeroGroup) : G) y = (κ z : ℂ)⁻¹ • y := fun z y =>
    hπc ⟨((z : (R).zeroGroup) : G), z.2⟩ y
  have hxN : (R).IsNormalizedInverseCoefficient π μ' (x : P₀.Space) d := by
    obtain ⟨hnorm, hd, -, hint⟩ := hx
    refine ⟨?_, hnorm, hd, ?_⟩
    · have hfin : (x : P₀.Space) ∈
          Archimedean.kFiniteVectors P₀.linearAction (R).maximalCompact := by
        rw [Archimedean.kFiniteVectors, finitePart_harrisSimilitude_eq D C P₀.linearAction hψ₀]
        exact x.property
      exact hfin
    · dsimp only
      intro y z
      obtain ⟨h1, h2⟩ := hint y z
      refine ⟨(integrable_map_equiv eM _).mpr h1, ?_⟩
      have hI := integral_map_equiv (μ := μ) eM (fun g : (R).zeroGroup =>
        ⟪⟪(x : P₀.Space), π.action (g : G)⁻¹ y⟫_ℂ, ⟪(x : P₀.Space), π.action (g : G)⁻¹ z⟫_ℂ⟫_ℂ)
      exact (congrArg (fun I => (d : ℂ) * I) hI).trans h2
  -- the compact tests on `harrisSimilitude D C`
  let φ : G → ℂ := fun g => a.sum fun f s => s * f.val.toFun g
  have hφ : φ ∈ RealReductive.TestFunction (R) χA := by
    have hφeq : φ = a.sum fun f s => s • (harrisSimilitudeTestFunction D C f.val : G → ℂ) := by
      funext g
      simp only [φ, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        harrisSimilitudeTestFunction_apply]
    rw [hφeq]
    exact Submodule.sum_mem _ fun f _ =>
      Submodule.smul_mem _ _ (harrisSimilitudeTestFunction D C f.val).2
  have hφZ : ∀ (z : harrisCentralZeroGroup D C) (g : (R).zeroGroup),
      φ ((z : (R).zeroGroup) * g : (R).zeroGroup) = (κ z : ℂ) * φ (g : G) := by
    intro z g
    simp only [φ, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun f _ => ?_
    rw [Subgroup.coe_mul, f.property ⟨((z : (R).zeroGroup) : G), z.2⟩ (g : G)]
    exact mul_left_comm _ _ _
  have hreg : (R).IsRegular ((e₁ (normalized σ γ) : (R).zeroGroup) : G) :=
    harrisSimilitude_isRegular_normalized D C hγ
  have key := hS (harrisSimilitudeSplitRankOne D C) hconn μ' hμ' χA hχA (harrisCentralZeroGroup D C)
    (isCompact_harrisCentralZeroGroup D C) le_rfl κ hκ π (x : P₀.Space) d hπirr hπds hπA hπZ
    hxN φ hφ hφZ t
  refine (orbitalIntegralOn_harrisCoefficient_add_tests D C hμ hds hχ hx t a hγ O).symm.trans
    (key ?_ (e₁ (normalized σ γ)) hreg (harrisOrbitalMeasureData D C O))
  -- the tempered hypothesis on `harrisSimilitude D C`
  intro τ Θ hτirr hτtemp hτA hτZ hΘ
  have := (R).secondCountableTopology
  have hsep := HilbertRepresentation.separableSpace_of_isIrreducible τ hτirr
  have hadm := isAdmissible_of_isIrreducible_isUnitaryOnZeroGroup τ hτirr hτtemp.1 χA hχA hτA
  obtain ⟨P, e, he⟩ := hRep τ hsep hτirr hadm
  have hτc := action_center_of_split_zero D C χ τ hτA hτZ
  have hPc : ∀ (z : Subgroup.center G) (y : P.Space), P.action z.val y = (χ z : ℂ)⁻¹ • y := by
    intro z y
    rw [← e.apply_symm_apply y, ← he, hτc, map_smul]
  have hPχ := hasCentralCharacter_of_action_center D C P hPc
  have hψP := action_scalarPoint_eq_positiveScalarInverseCharacter D C P hPχ
  have hPtemp : P.IsTempered μ :=
    (isTempered_map_normOneZeroGroupEquiv_iff D C P μ hψP).mp
      (isTempered_of_linearIsometryEquiv (ρ := harrisHilbertRepresentation D C P) e he hτtemp)
  -- the character on the norm-one group
  let Θ₁ : G₁ → ℂ := fun g => Θ (e₁ g)
  have hc := (cartanSubgroupRankOneStatement.{w, w} _ _ (R) hconn
    (harrisSimilitudeSplitRankOne D C)).2.2.1
  let U : Set G₁ := {g | (R).IsRegular g.val}
  have hUo : IsOpen U := hc.1.preimage (e₁).continuous
  have hae : ∀ᵐ g ∂μ, (R).IsRegular (g : G₁).val :=
    ae_of_ae_map (e₁).continuous.measurable.aemeasurable (hc.2.1 μ' hμ')
  have hΘc : ContinuousOn Θ₁ U := hΘ.1.comp (e₁).continuous.continuousOn fun g hg => hg
  have htrτ : ∀ f : KottwitzReal.TestFunction σ χ,
      Integrable (fun g : G₁ => f.toFun g.val * Θ₁ g) μ ∧
        HasTraceOn τ.action (normOne σ) μ f.toFun (∫ g : G₁, f.toFun g.val * Θ₁ g ∂μ) := by
    intro f
    have hf := (harrisSimilitudeTestFunction D C f).2
    have hI := hΘ.2.1 _ hf
    have hT := hΘ.2.2 _ hf
    have hInt : ∫ g : (R).zeroGroup, (harrisSimilitudeTestFunction D C f : G → ℂ) g * Θ g ∂μ' =
        ∫ g : G₁, f.toFun g.val * Θ₁ g ∂μ :=
      integral_map_equiv eM (fun g : (R).zeroGroup =>
        (harrisSimilitudeTestFunction D C f : G → ℂ) g * Θ g)
    rw [hInt] at hT
    exact ⟨(integrable_map_equiv eM _).mp hI,
      (hasTraceOn_map_normOneZeroGroupEquiv_iff _ _ τ.action μ _ _).mp hT⟩
  have htrP : ∀ f : KottwitzReal.TestFunction σ χ,
      Integrable (fun g : G₁ => f.toFun g.val * Θ₁ g) μ ∧
        HasTraceOn P.action (normOne σ) μ f.toFun (∫ g : G₁, f.toFun g.val * Θ₁ g ∂μ) :=
    fun f => ⟨(htrτ f).1, hasTraceOn_of_linearIsometryEquiv e he (htrτ f).2⟩
  have hcov : ∀ (z : G₁) (hz : z.val ∈ Subgroup.center G) (g : G₁), (R).IsRegular g.val →
      Θ₁ (z * g) = (χ ⟨z.val, hz⟩ : ℂ)⁻¹ * Θ₁ g := by
    intro z hz g hg
    exact eqOn_mul_of_hasTraceOn D C χ hχs μ τ.action Θ₁ hUo hΘc htrτ z hz _
      (hτc ⟨z.val, hz⟩) (fun g' hg' => ((R).isRegular_mul_iff_of_mem_center hz g'.val).mpr hg')
      hg
  have hPΘ := isRegularCharacterFunction_harrisRegularCharacterExtension C P μ χ hχs Θ₁ hΘc
    hcov hae htrP
  -- the Harris hypothesis, moved back to `⁰G`
  have hext : ∀ᵐ g ∂μ, harrisRegularCharacterExtension C χ Θ₁ (g : G₁).val = Θ₁ g := by
    filter_upwards [hae] with g hg
    rw [harrisRegularCharacterExtension_normOne]
    simp only [hg, ↓reduceIte]
  have hvan0 := hvan P (harrisRegularCharacterExtension C χ Θ₁) hPtemp hPχ hPΘ
  have hb : ∫ g : G₁, b g * harrisRegularCharacterExtension C χ Θ₁ g.val ∂μ =
      ∫ g : G₁, b g * Θ₁ g ∂μ :=
    integral_congr_ae (hext.mono fun g hg => by simp only [hg])
  have hf : ∀ f : {f : KottwitzReal.TestFunction σ χ // IsCentrallyCovariant D f},
      ∫ g : G₁, f.val.toFun g.val * harrisRegularCharacterExtension C χ Θ₁ g.val ∂μ =
        ∫ g : G₁, f.val.toFun g.val * Θ₁ g ∂μ :=
    fun f => integral_congr_ae (hext.mono fun g hg => by simp only [hg])
  simp only [hb, hf] at hvan0
  have hF : ∀ f : {f : KottwitzReal.TestFunction σ χ // IsCentrallyCovariant D f},
      Integrable (fun g : G₁ => f.val.toFun g.val * Θ₁ g) μ := fun f => (htrτ f.val).1
  have hfinal := integral_finsupp_add_mul_eq_zero a (fun f (g : G₁) => f.val.toFun g.val) b Θ₁ t
    hF hvan0
  exact (integral_map_equiv eM (fun g : (R).zeroGroup =>
    (φ (g : G) + t * (R).normalizedInverseCoefficient π (x : P₀.Space) d g) * Θ g)).trans hfinal

/-- The implication `HarrisNormOneCoefficientOrbitalVanishingReductionStatement D C`, by
`harrisNormOneCoefficientOrbitalVanishing_of_density`. -/
theorem harrisNormOneCoefficientOrbitalVanishingReduction :
    HarrisNormOneCoefficientOrbitalVanishingReductionStatement.{u, v, w, h} D C :=
  fun hS => harrisNormOneCoefficientOrbitalVanishing_of_density D C hS

end Langlands.RealReductive.Bridge
