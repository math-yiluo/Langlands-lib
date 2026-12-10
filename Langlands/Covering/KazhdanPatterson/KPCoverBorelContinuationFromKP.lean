import Langlands.Covering.CentralCoverSmoothEisensteinStatements
import Langlands.Covering.KazhdanPatterson.KPCoverBorelContinuationTransport

/-! # Transport of a KP intertwining continuation to standard Borel character parameters -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Filter MeasureTheory NumberField Topology
open Langlands.Analysis.Meromorphic Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.NormalizedTwoCocycle.Extension (projection)
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "G" => kpLinearScheme K r
local notation "F" => family K r
local notation "J" => kpBorelIndex K r
local notation "P" => StandardParabolicFamily.P (family K r) (kpBorelIndex K r)
local notation "pB" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "iUB" => StandardParabolicFamily.iU (family K r) (kpBorelIndex K r)
local notation "lB" => StandardParabolicFamily.l (family K r) (kpBorelIndex K r)
local notation "hK" => isIwasawaCompact_p_blockIndex K r (BlockShape.singletons r)
local notation "e" => kpBorelParameterEquiv K r
local notation "regular" => ((F).rootPresentation J).IsRegularParameter
  (kpBorelSplitComponent_isSplitTorus (K := K) (r := r))
  (kpBorelDiagonal_isSplitTorus (K := K) (r := r))

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (G).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpBorelRadicalAffine :
    IsAffine ((F).U J).X.left :=
  isAffine_left_of_isClosedSubgroup K (iUB ≫ pB) (by
    unfold IsClosedSubgroup
    infer_instance)

private local instance kpBorelMonoFactor (I : StandardIndex K G (F).i (F).ν) :
    Mono (CommGroupScheme.groupHom ((F).f I)).hom.hom.left :=
  ((F).rootPresentation I).mono_groupHom_f

private local instance kpBorelWeylFintype : Fintype (relativeWeylGroup (family K r).i) :=
  let := (F).connectedReductive.finite_relativeWeylGroup (F).i (F).maximalSplit
  Fintype.ofFinite _

private local instance : MeasurableSpace (Adeles K) := borel _

variable {n : ℕ} [NeZero n] {C : Type w} [CommGroup C]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) C)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : C, a ^ n = 1)
  (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "op" => fun (s : Equiv.Perm (Fin r)) =>
  intertwiningOperator hK hK (kpCoverProjection D) (kpCoverRationalLift D σ)
    iUB lB iUB (kpStandardBorelUnipotentLift D hpowers)
    (kpBorelLeviWeylMap K r s) (kpBorelLeviProjection K r)
    (permPoint (CommRingCat.of K) s)

/-- Meromorphy in the KP diagonal parameters and the KP chamber agreement give
a continuation of the scheme-theoretic standard Borel intertwining operator. -/
def KPCoverBorelContinuationFromKPStatement : Prop :=
  letI := D.adelicTopology
  ∀ (s : Equiv.Perm (Fin r)) (ω : kpPowerCenterPreimage D c →* ℂˣ) (f : E → ℂ),
    f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω →
    ∀ (haar : Measure (Adeles K)), IsCovolumeOneAdeleHaar haar →
    ∀ (M : (Fin r → ℂ) → E → ℂ) (Δ : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) Δ) →
      IsKPIntertwiningContinuation p
        (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) haar s)
        s f M →
      IsCoverMeromorphicContinuationOn regular (op s f) (fun lam => M ((e).symm lam)) (e '' Δ)

set_option maxHeartbeats 1500000 in
theorem kpCoverBorelContinuationFromKP :
    KPCoverBorelContinuationFromKPStatement D c σ hOpen hπ hpowers hσ := by
  intro s ω f hf haar hhaar M Δ hmer hcontinue
  let := D.adelicTopology
  refine ⟨fun g => (isMeromorphicInCoordinatesOn_kpBorelParameterEquiv_symm_iff
    (K := K) (fun ν => M ν g) Δ).mpr (hmer g), ?_⟩
  have h := (isKPIntertwiningContinuation_iff_character D c σ hOpen hπ hpowers hσ s hf
    haar hhaar (fun lam => M ((e).symm lam))).mp
    (by simpa only [LinearEquiv.symm_apply_apply] using hcontinue)
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun lam hlam => (hR lam hlam).trans ?_⟩
  obtain ⟨ν, rfl⟩ := (e).surjective lam
  rw [LinearEquiv.symm_apply_apply, kpBorelParameterEquiv_apply]
  rfl

end Langlands.KazhdanPatterson
