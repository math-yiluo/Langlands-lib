import Langlands.Covering.KazhdanPatterson.KPEisensteinBorelInvarianceProof
import Langlands.Analysis.Meromorphic.CoordinateGluing
import Langlands.Covering.KazhdanPatterson.KPCoverBorelRegularity
import Langlands.Covering.KazhdanPatterson.KPCoverBorelIntertwiningOperator
import Langlands.Group.GL.ParabolicQuotient
import Langlands.Group.GL.UpperCorrectionHaar

/-! # The standard Borel continuation relations in diagonal coordinates -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Filter MeasureTheory NumberField Topology
open Langlands.Analysis.Meromorphic Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.NormalizedTwoCocycle.Extension (projection)
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "G" => kpLinearScheme K r
local notation "B" => BlockShape.singletons r
local notation "F" => family K r
local notation "J" => kpBorelIndex K r
local notation "P" => StandardParabolicFamily.P (family K r) (kpBorelIndex K r)
local notation "pStd" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "Rpr" => StandardParabolicFamily.rootPresentation (family K r) (kpBorelIndex K r)
local notation "hK" => isIwasawaCompact_p_blockIndex K r (BlockShape.singletons r)
local notation "e" => kpBorelParameterEquiv K r

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpBorelMonoFactor (I : StandardIndex K G (F).i (F).ν) :
    Mono (CommGroupScheme.groupHom ((F).f I)).hom.hom.left :=
  ((F).rootPresentation I).mono_groupHom_f

private local instance : MeasurableSpace (Adeles K) := borel _

omit [NumberField K] in
theorem kpBorelSplitComponent_isSplitTorus :
    IsSplitTorus (StandardParabolicFamily.A (family K r) (kpBorelIndex K r)).toGrp :=
  ((F).isCompatible J).splitComponent.isCentralSplitTorus.1.1

omit [NumberField K] in
theorem kpBorelDiagonal_isSplitTorus : IsSplitTorus (F).T.toGrp :=
  (F).maximalSplit.isSplitSubtorus.1

local notation "hA" => kpBorelSplitComponent_isSplitTorus (K := K) (r := r)
local notation "hT" => kpBorelDiagonal_isSplitTorus (K := K) (r := r)

omit [NumberField K] in
/-- Meromorphy in the diagonal chart is equivalent to meromorphy in linear
coordinates after transport to the Borel character parameter space. -/
theorem isMeromorphicInCoordinatesOn_kpBorelParameterEquiv_symm_iff
    (f : (Fin r → ℂ) → ℂ) (D : Set (Fin r → ℂ)) :
    IsMeromorphicInCoordinatesOn (fun lam => f ((e).symm lam)) (e '' D) ↔
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) f D := by
  have hD : e ⁻¹' (e '' D) = D := Set.preimage_image_eq _ (e).injective
  have hf : (fun lam => f ((e).symm lam)) ∘ e = f := by
    funext ν
    rw [Function.comp_apply, LinearEquiv.symm_apply_apply]
  constructor
  · intro hm
    simpa only [hD, hf] using hm.2 r e
  · intro hm
    let : FiniteDimensional ℂ (ComplexCharacterParameter K P) :=
      LinearMap.finiteDimensional_of_surjective (e).toLinearMap
        (LinearMap.range_eq_top.mpr (e).surjective)
    apply isMeromorphicInCoordinatesOn_of_coordinates e
    rwa [hD, hf]

/-- A statement valid for all sufficiently regular standard Borel parameters is
equivalent to its diagonal-coordinate version valid for all sufficiently regular tuples. -/
theorem kpBorel_eventually_regular_iff [Fintype (relativeWeylGroup (family K r).i)]
    (Q : ComplexCharacterParameter K P → Prop) :
    (∃ R : ℝ, ∀ lam, (Rpr).IsRegularParameter hA hT R lam → Q lam) ↔
      (∃ R : ℝ, ∀ ν, IsKPRegularParameter R ν → Q (e ν)) := by
  constructor
  · rintro ⟨R, hR⟩
    obtain ⟨R', hR'⟩ := kpBorel_exists_kpRegularThreshold K r R
    exact ⟨R', fun ν hν => hR _ (by simpa only [kpBorelParameterEquiv_apply] using hR' ν hν)⟩
  · rintro ⟨R, hR⟩
    obtain ⟨R', hR'⟩ := kpBorel_exists_regularThreshold K r R
    refine ⟨R', fun lam hlam => ?_⟩
    obtain ⟨ν, rfl⟩ := (e).surjective lam
    exact hR ν (hR' ν (by simpa only [kpBorelParameterEquiv_apply] using hlam))

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : A, a ^ n = 1)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

/-- The Eisenstein series for the standard Borel on the cover, in diagonal parameters. -/
def kpStandardBorelEisensteinSeries (f : E → ℂ) (ν : Fin r → ℂ) : E → ℂ :=
  eisensteinSeries hK (kpCoverProjection D) (kpCoverRationalLift D σ) f (e ν)

set_option maxHeartbeats 900000 in
/-- The scheme Eisenstein series in the Borel character chart equals the matrix
Eisenstein series of the flat inducing section. -/
theorem kpStandardBorelEisensteinSeries_eq
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : E → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω) (ν : Fin r → ℂ) :
    kpStandardBorelEisensteinSeries D σ f ν = kpEisensteinSeries D σ (flatBorelFamily p f ν) := by
  have hπσ (a : RationalGL K r) :
      GeneralLinearGroupPoints.adelicEquiv K r (kpCoverProjection D (σ a)) =
        AdelicGL.rational K r a := by
    change GeneralLinearGroupPoints.adelicEquiv K r
      ((GeneralLinearGroupPoints.adelicEquiv K r).symm (p (σ a))) = _
    rw [MulEquiv.apply_symm_apply, hσ]
  have hcomp : (GeneralLinearGroupPoints.adelicEquiv K r).toMonoidHom.comp
      (kpCoverProjection D) = p :=
    MonoidHom.ext fun x => (GeneralLinearGroupPoints.adelicEquiv K r).apply_symm_apply (p x)
  funext g
  rw [kpStandardBorelEisensteinSeries, kpBorelParameterEquiv_apply, kpCoverRationalLift,
    eisensteinSeries_kpBorelParameter (kpCoverProjection D) σ hπσ f
      (kpEisensteinSectionsBorelInvariance K n r _ D c hOpen hπ hpowers σ hσ _ _ hf) ν g, hcomp]
  rfl

/-- The regular agreement in KP Eisenstein continuation is equivalent to regular
agreement with the scheme series in character parameters. -/
theorem isKPEisensteinContinuation_iff_character
    [Fintype (relativeWeylGroup (family K r).i)]
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : E → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (E' : ComplexCharacterParameter K P → E → ℂ) :
    IsKPEisensteinContinuation p (kpEisensteinSeries D σ) f (fun ν => E' (e ν)) ↔
      ∃ R : ℝ, ∀ lam, (Rpr).IsRegularParameter hA hT R lam →
        E' lam = eisensteinSeries hK (kpCoverProjection D) (kpCoverRationalLift D σ) f lam := by
  rw [kpBorel_eventually_regular_iff (K := K) (r := r)]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, fun ν hν => ?_⟩
    change E' (e ν) = kpStandardBorelEisensteinSeries D σ f ν
    rw [kpStandardBorelEisensteinSeries_eq D c σ hOpen hπ hpowers hσ hf]
    exact hR ν hν _ (isFlatBorelFamily_flatBorelFamily p f)
  · rintro ⟨R, hR⟩
    refine ⟨R, fun ν hν family hfamily => ?_⟩
    rw [hfamily.eq_flatBorelFamily, ← kpStandardBorelEisensteinSeries_eq D c σ hOpen hπ hpowers hσ hf]
    exact hR ν hν

set_option maxHeartbeats 1300000 in
/-- The regular agreement in KP intertwining continuation is equivalent to regular
agreement with the normalized standard Borel operator in character parameters. -/
theorem isKPIntertwiningContinuation_iff_character
    [Fintype (relativeWeylGroup (family K r).i)]
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) (s : Equiv.Perm (Fin r))
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : E → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar)
    (M' : ComplexCharacterParameter K P → E → ℂ) :
    letI := D.adelicTopology
    IsKPIntertwiningContinuation p
        (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) haar s)
        s f (fun ν => M' (e ν)) ↔
      ∃ R : ℝ, ∀ lam, (Rpr).IsRegularParameter hA hT R lam →
        M' lam = kpStandardBorelIntertwiningOperator D σ hpowers s f ((e).symm lam) := by
  let := D.adelicTopology
  rw [kpBorel_eventually_regular_iff (K := K) (r := r)]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, fun ν hν => ?_⟩
    rw [LinearEquiv.symm_apply_apply]
    funext g
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
    have hν' := hR ν hν _ (isFlatBorelFamily_flatBorelFamily p f) g t ht
    have hOp := borelIntertwiningIntegral_eq_twist_kpStandardBorelIntertwiningOperator
      D σ hpowers s hOpen hπ hσ hf haar hhaar ν g ht
    apply mul_left_cancel₀ (a := borelHeightCharacter (kpWeylParameter s ν) t) ?_ (hν'.symm.trans hOp)
    rw [borelHeightCharacter_eq_exp_sum]
    exact Complex.exp_ne_zero _
  · rintro ⟨R, hR⟩
    refine ⟨R, fun ν hν family hfamily g t ht => ?_⟩
    rw [hfamily.eq_flatBorelFamily,
      borelIntertwiningIntegral_eq_twist_kpStandardBorelIntertwiningOperator D σ hpowers s
        hOpen hπ hσ hf haar hhaar ν g ht]
    change _ = borelHeightCharacter (kpWeylParameter s ν) t * M' (e ν) g
    rw [hR ν hν, LinearEquiv.symm_apply_apply]

end Langlands.KazhdanPatterson
