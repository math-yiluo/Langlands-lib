import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelCutoff
import Langlands.Covering.KazhdanPatterson.KPRankTwoTruncationEstimate
import Langlands.Global.AdelicTruncationCorootPairing
import Langlands.Global.AdelicWavePacketCorootDenominators
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

private local instance (fam : StandardParabolicFamily F G) (J : Langlands.Global.StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left := (fam.standardPresentation J).mono_groupHom_f

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "idxA" => familyIndex (Fam)
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
open Langlands.GroupScheme.RealTorusSpace
open scoped Classical
local notation "X₁" => (Fin 1 → ℝ)
local notation "P₀" => Standard.parabolicScheme i ν J.roots
local notation "p₀" => Standard.parabolicHom i ν J.roots

/-- The relative line in any ambient parameter chart, with scalar coordinate on `Fin 1`. -/
def corootPath {V : Type*} [AddCommGroup V] [Module ℝ V] {U : Submodule ℝ V}
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] V) (er : X₁ ≃ₗ[ℝ] U) : ℝ →ₗ[ℝ] (Fin n → ℝ) where
  toFun s := e.symm (er (fun _ => s)).val
  map_add' s t := by
    change e.symm (er ((fun _ => s) + (fun _ => t))).val = _
    rw [map_add, Submodule.coe_add, map_add]
  map_smul' a s := by
    change e.symm (er (a • (fun _ => s))).val = _
    rw [map_smul, Submodule.coe_smul, map_smul, RingHom.id_apply]

variable {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J.roots))
  (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))

theorem corootPath_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {U : Submodule ℝ V}
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] V) (er : X₁ ≃ₗ[ℝ] U) (s : ℝ) : e (corootPath e er s) = (er (fun _ => s)).val :=
  e.apply_symm_apply _

include hν in
/-- A relative parameter annihilates the split centre, so its torus restriction lies in
the relative root span. -/
theorem relative_parameter_rootSpan (x : relativeParameterSpace (F := F) p₀) :
    restrictToTorus F i ν J.roots x.val ∈ relativeRootSpanReal i := by
  let r := (Fam).standardPresentation (idxA J)
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  have hZ := RestrictionSplitCentre.isSplitComponent_canonicalComponent F G
  obtain ⟨f, hf, -⟩ := (Langlands.GroupScheme.relativeCentralDirections.2 F G
    hG T i hi).2.2.2.2.2.2 _ _ hZ
  have hrange := (hZ.restriction_kernels_eq_relativeRootSpans rootAnnihilatorCentrality
    hi.isSplitSubtorus.1 f hf).2
  have hcomp : CommGroupScheme.groupHom f ≫ torusToParabolic F i ν J.roots = splitCentreParabolicLift r := by
    apply (Standard.isRepresentedBy_parabolicHom i ν J.roots).hom_ext
    rw [Category.assoc, torusToParabolic_comp, hf]
    exact (splitCentreParabolicLift_comp r).symm
  have hx : x.val ∈ relativeParameterSpace ((Fam).p (idxA J)) := x.property
  rw [relativeParameterSpace_eq_ker_centralRestriction r, LinearMap.mem_ker, ← hcomp] at hx
  change rationalCharacterRestrictReal (CommGroupScheme.groupHom f ≫ torusToParabolic F i ν J.roots) x.val = 0 at hx
  rw [← rationalCharacterRestrictReal_comp_apply, ← LinearMap.mem_ker, hrange] at hx
  exact hx

include hν in
/-- Along this path all parameters have the same central frequency. -/
theorem corootPath_sub_mem (s t : ℝ) :
    restrictToTorus F i ν J.roots (e (corootPath e er s)) -
      restrictToTorus F i ν J.roots (e (corootPath e er t)) ∈ relativeRootSpanReal i := by
  rw [corootPath_apply, corootPath_apply]
  exact (relativeRootSpanReal i).sub_mem (relative_parameter_rootSpan hG hi hν J _)
    (relative_parameter_rootSpan hG hi hν J _)

omit [NumberField F] in
/-- The family coroot and the truncation coroot give the same parameter pairing. -/
theorem corootPairing_eq (α : (Fam).relativeSimpleRoots (idxA J)) (x : RealCharacterParameter F P₀) :
    realParameterPairing F P₀ x (toCharacterDual F i ν J.roots (corootVector (Fam).coroots α.val)) =
      realParameterPairing F ((Fam).P (idxA J)) x ((Fam).relativeCoroot (idxA J) α) := by
  have ht : torusToParabolic F i ν J.roots = (Fam).torus (idxA J) ≫ (Fam).l (idxA J) := by
    apply (Standard.isRepresentedBy_parabolicHom i ν J.roots).hom_ext
    exact (torusToParabolic_comp F i ν J.roots).trans
      ((Category.assoc ((Fam).torus (idxA J)) ((Fam).l (idxA J)) ((Fam).p (idxA J))).trans ((Fam).torus_comp (idxA J))).symm
  have hres : restrictToTorus F i ν J.roots = (Fam).torusRestrictReal (idxA J) := by
    unfold restrictToTorus StandardParabolicFamily.torusRestrictReal
    rw [ht]
  rw [realParameterPairing_toCharacterDual, StandardParabolicFamily.relativeCoroot,
    StandardParabolicFamily.realParameterPairing_splitDual, StandardParabolicFamily.chamberEmbedding_apply_eq_torusRestrictReal,
    hres, corootVector, dite_eq_left ((Fam).mem_relativeRoots_of_mem_relativeSimpleRoots (idxA J) α)]
  rfl

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The simple coroot points strictly into the positive chamber in rank one. -/
theorem corootRay_positive (α : characterLattice T) (hα : simpleRelativeRoots i ν = {α}) :
    ∀ β ∈ simpleRelativeRoots i ν, 0 < RealTorusSpace.eval T β (corootVector D α) := by
  have hr := simpleRelativeRoots_subset_relativeRoots i ν (show α ∈ simpleRelativeRoots i ν by simp [hα])
  rw [hα]
  intro β hβ
  obtain rfl := Set.mem_singleton_iff.mp hβ
  rw [corootVector, dite_eq_left hr, eval_eq_pair, D.pair_root_realCoroot ⟨β, hr⟩]
  norm_num

end Langlands.KazhdanPatterson.RankTwoMoments
