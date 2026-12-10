import Langlands.Covering.CentralCoverTorusCommonDomainStatement
import Langlands.Covering.KazhdanPatterson.KPCoverBorelInducingSubgroup
import Langlands.Covering.KazhdanPatterson.KPEisensteinExponentExistence

/-! # The standard Borel induced model for smooth and compact-finite sections -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Filter NumberField Topology
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open Langlands.Covering.CentralCover
open Langlands.GeneralLinear Langlands.Global Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.NormalizedTwoCocycle.Extension (projection)
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {C : Type w} [CommGroup C]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) C)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : C, a ^ n = 1)
  (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)
  {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

local notation "E" => D.cocycle.Extension
local notation "T" => kpAdelicTorusPreimage D
local notation "S" => kpRationalPowerCenterSubgroup D c σ
local notation "Z" => kpPowerCenterPreimage D c
local notation "π" => kpCoverProjection D
local notation "Γ" => kpStandardBorelCoverSubgroup D σ hpowers
local notation "pB" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "lB" => StandardParabolicFamily.l (family K r) (kpBorelIndex K r)
local notation "hK" => isIwasawaCompact_p_blockIndex K r (BlockShape.singletons r)

/-- Every inducing datum at the standard Borel gives the rational power-center model
for both smooth and standard archimedean compact-finite sections. -/
def KPCoverBorelInducedModelStatement : Prop :=
  letI := D.adelicTopology
  (0 < N) → IsClosedSubgroup rho →
  (T ⊓ Subgroup.centralizer (S : Set E) = S) →
  (∀ a ∈ Z, ∀ b ∈ T, a * b = b * a) →
  ∀ (H : Subgroup E) (χ : H →* ℂˣ),
    IsCoverTorusInducingCharacter π pB lB (kpCoverRationalLift D σ) H χ →
    ∃ hHS : H = S, ∃ (ε : C →* ℂˣ) (ω : Z →* ℂˣ) (l : Fin r → ℝ),
      Function.Injective ε ∧ IsKPEisensteinCharacter D c σ ε ω ∧
      IsKPEisensteinExponent D c ω l ∧
      IsKPRationalExtension D c σ ω (χ.comp (Subgroup.inclusion hHS.ge)) ∧
      coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ =
        (kpEisensteinSections D c σ hOpen hπ hpowers hσ ω : Set (E → ℂ)) ∧
      coverCompactFiniteTorusSections hsmooth hcalc rho π Γ hK H χ =
        (kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ ω : Set (E → ℂ))

set_option maxHeartbeats 2400000 in
theorem kpCoverBorelInducedModel :
    KPCoverBorelInducedModelStatement D c σ hOpen hπ hpowers hσ rho hsmooth hcalc := by
  intro hN hrho hSmax hcentral H χ hχ
  let := D.adelicTopology
  obtain ⟨hHS, ε, ω, hε, hω, hExt⟩ :=
    kpCoverBorelInducingSubgroup D c σ hSmax hcentral H χ hχ
  subst H
  obtain ⟨l, hl⟩ := kpEisensteinExponentExistence D c σ hpowers hσ hOpen hπ ε ω hω
  have hs : coverSmoothTorusSections hsmooth hcalc rho π Γ hK S χ =
      (kpEisensteinSections D c σ hOpen hπ hpowers hσ ω : Set (E → ℂ)) := by
    change kpStandardBorelTorusSections D c σ hpowers rho hsmooth hcalc χ = _
    exact kpStandardBorelTorusSections_eq D c σ hOpen hπ hpowers rho hsmooth hcalc
      hσ hN hrho hSmax hω hl hExt
  refine ⟨rfl, ε, ω, l, hε, hω, hl, hExt, hs, ?_⟩
  ext f
  change (f ∈ coverSmoothTorusSections hsmooth hcalc rho π Γ hK S χ ∧
    IsInfiniteSubgroupFinite π ((AdelicBlockEisensteinGeometry.standardCompactPoints K r).comap
      (AdelicGroupPoints.ofInfinite K (kpLinearScheme K r)).toMonoidHom) f) ↔ _
  rw [hs, ← kpArchimedeanCompact_eq_comap_ofInfinite K r]
  exact (mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ).symm

end Langlands.KazhdanPatterson
