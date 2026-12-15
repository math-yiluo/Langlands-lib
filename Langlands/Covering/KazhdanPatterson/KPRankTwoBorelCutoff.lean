import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelPlancherel
import Langlands.Covering.KazhdanPatterson.KPRankTwoEisensteinCutoff

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

section Family
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "B" => fam.bot
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
private local instance (J : Idx) : Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left :=
  (fam.standardPresentation J).mono_groupHom_f

variable [Fintype (relativeWeylGroup fam.i)]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)

attribute [local instance] StandardParabolicFamily.closedU

/-- The expansion on compact cutoffs in the coordinate dual to the given coroot. -/
def MinimalCutoffExpansion (α : fam.relativeSimpleRoots B) : Prop :=
  ∃ er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (fam.p B),
    (∀ x, realParameterPairing F (fam.P B) (er x).val (fam.relativeCoroot B α) = x 0) ∧
    CutoffExpansion (iU := fam.iU B) (fam.standardPresentation B)
      (fam.isSplitTorus_splitComponent B) fam.isSplitTorus_torus fam.connectedReductive
      (hK B) rho hs hc er

theorem minimalCutoffExpansion (α : fam.relativeSimpleRoots B)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    (hp : MinimalPlancherel fam hK rho hs hc α) :
    MinimalCutoffExpansion fam hK rho hs hc α := by
  refine hp.elim fun er h => ⟨er, h.1, ?_⟩
  have he := lineExpansion (fam.standardPresentation B) (fam.isSplitTorus_splitComponent B)
    fam.isSplitTorus_torus fam.connectedReductive (hK B) rho hs hc er (minimalReflection fam α).val
    (fam.isUnipotentRadical B) (fam.isIso_subgroupMultiplication_levi_radical B) hN hr hk h.2
  exact cutoffExpansion (fam.standardPresentation B) (fam.isSplitTorus_splitComponent B)
    fam.isSplitTorus_torus fam.connectedReductive (hK B) rho hs hc er (fam.isUnipotentRadical B)
    hN hr hk he

end Family
section GLTwo
open Langlands.Global.GeneralLinearStandardFamily Langlands.Global.AdelicBlockEisensteinGeometry

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

variable (F : Type) [Field F] [NumberField F]
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "𝓕" => family F 2
local notation "std" => MatrixRepresentation.standard (Fin 2) (CommRingCat.of F)

/-- The continuous diagonal for GL₂ is an absolutely convergent sum of Borel Eisenstein pairings on each compact cutoff. -/
theorem borelCutoffExpansion [Fintype (relativeWeylGroup (𝓕).i)]
    {d : ℕ} (hs : SmoothOfRelativeDimension d (GLG).X.hom)
    (hc : AdelicDifferentialCommutator F GLG hs) :
    MinimalCutoffExpansion (𝓕) (isIwasawaCompact_p F 2) std hs hc (borelRoot F) := by
  have hr : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (GLG).X.left)
    infer_instance
  exact minimalCutoffExpansion (𝓕) (isIwasawaCompact_p F 2) std hs hc (borelRoot F)
    (by decide) hr (standardCompactPoints_isMaximalCompact F 2) (borelPlancherel F hs hc)

theorem exists_borelCutoffExpansion :
    ∃ (_ : Fintype (relativeWeylGroup (𝓕).i)) (d : ℕ) (hs : SmoothOfRelativeDimension d (GLG).X.hom)
      (hc : AdelicDifferentialCommutator F GLG hs),
      MinimalCutoffExpansion (𝓕) (isIwasawaCompact_p F 2) std hs hc (borelRoot F) := by
  refine (exists_borelPlancherel F).elim fun hW h => h.elim fun d h' => h'.elim fun hs h'' => ?_
  refine h''.elim fun hc _ => ?_
  let _ := hW
  exact ⟨hW, d, hs, hc, borelCutoffExpansion F hs hc⟩

end GLTwo
end Langlands.KazhdanPatterson.RankTwoMoments
