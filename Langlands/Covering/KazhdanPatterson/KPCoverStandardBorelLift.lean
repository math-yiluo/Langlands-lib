import Langlands.Covering.KazhdanPatterson.KPCoverBorelData
import Langlands.Covering.KazhdanPatterson.KPCoverBorelParameters

/-! # The unipotent lift in the standard Borel presentation -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Covering.CentralCover (IsUnipotentLift)
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "B" => BlockShape.singletons r
local notation "pStd" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "uStd" => StandardParabolicFamily.iU (family K r) (kpBorelIndex K r)
local notation "pBlock" => blockParabolicHom (Fin r) (CommRingCat.of K) (blockShapeWeight B)
local notation "uBlock" => AdelicBlockEisensteinGeometry.blockUnipotentInclusion K B

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

variable (K r) in
/-- The two Borel presentations have the same adelic unipotent image in `GL_r`. -/
theorem parabolicUnipotentImage_kpBorelIndex :
    parabolicUnipotentImage K pStd uStd = parabolicUnipotentImage K pBlock uBlock := by
  change (SubgroupFunctor.range (uStd ≫ pStd)).carrier _ =
    (SubgroupFunctor.range (uBlock ≫ pBlock)).carrier _
  rw [range_iU_comp_p_blockIndex, AdelicBlockEisensteinGeometry.blockUnipotentInclusion_comp,
    (isRepresentedBy_blockUnipotent (Fin r) (CommRingCat.of K) (blockShapeWeight B)).2,
    blockUnipotent_blockShapeWeight]

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hpowers : ∀ a : A, a ^ n = 1)

/-- The canonical unipotent lift, with domain the adelic image of the standard Borel radical. -/
def kpStandardBorelUnipotentLift : parabolicUnipotentImage K pStd uStd →* D.cocycle.Extension :=
  (kpBorelUnipotentLift D hpowers).comp
    (Subgroup.inclusion (parabolicUnipotentImage_kpBorelIndex K r).le)

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in Filter.cofinite,
    IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)

include hOpen hπ hσ in
/-- The canonical lift of the standard Borel radical is continuous, projects to the subgroup
inclusion, and agrees with the rational splitting on the rational points of the radical. -/
theorem isUnipotentLift_kpStandardBorelUnipotentLift :
    letI := D.adelicTopology
    IsUnipotentLift (kpCoverProjection D) (kpCoverRationalLift D σ)
      (parabolicUnipotentImage K pStd uStd) (kpStandardBorelUnipotentLift D hpowers) := by
  let := D.adelicTopology
  let incl := Subgroup.inclusion (parabolicUnipotentImage_kpBorelIndex K r).le
  have hcont : Continuous incl := continuous_subtype_val.subtype_mk _
  have h := isUnipotentLift_kpBorelUnipotentLift D hpowers hOpen hπ σ hσ
  exact ⟨h.continuous.comp hcont, fun u => h.lift (incl u), fun u hu => h.rational (incl u) hu⟩

end Langlands.KazhdanPatterson
