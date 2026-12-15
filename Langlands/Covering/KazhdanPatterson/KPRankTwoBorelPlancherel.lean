import Langlands.Covering.KazhdanPatterson.KPRankTwoLinePlancherel
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelReflection
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelSpectrum
import Langlands.Global.AdelicStandardParabolicIwasawa
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics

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

omit [NumberField F] in
private theorem bot_minimal : IsMinimalParabolicSubgroup (fam.p B) := by
  have h := (fam.isCompatible B).minimal
  have heq := (fam.isCompatible B).parabolic_eq.trans (standardParabolic_empty_eq_dynamic_of_generic
    fam.i fam.ν fam.connectedReductive fam.maximalSplit fam.generic)
  have h : IsMinimalParabolicFunctor (SubgroupFunctor.range (fam.p B)) := by rw [heq]; exact h
  obtain ⟨P, p, hp, he⟩ := isMinimalParabolicFunctor_iff_exists.mp h
  refine ⟨(fam.isCompatible B).parabolic, ?_⟩
  intro Q q hq hle
  rw [← he] at hle ⊢
  exact hp.2 Q q hq hle

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
private local instance (J : Idx) : Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left :=
  (fam.standardPresentation J).mono_groupHom_f

variable [Fintype (relativeWeylGroup fam.i)]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)

attribute [local instance] StandardParabolicFamily.closedU

/-- The row Plancherel formula for a standard minimal parabolic with a single simple root. -/
def MinimalPlancherel (α : fam.relativeSimpleRoots B) : Prop :=
  ∃ er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (fam.p B),
    (∀ x, realParameterPairing F (fam.P B) (er x).val (fam.relativeCoroot B α) = x 0) ∧
    LinePlancherel (iU := fam.iU B) (fam.standardPresentation B)
      (fam.isSplitTorus_splitComponent B) fam.isSplitTorus_torus fam.connectedReductive
      (hK B) rho hs hc er (minimalReflection fam α).val

theorem minimalPlancherel (α : fam.relativeSimpleRoots B) (hα : ∀ β : fam.relativeSimpleRoots B, β = α)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    (hspan : (discreteSpectrum F G fam.connectedReductive)ᗮ = standardPacketSpace fam hK rho hs hc B) :
    MinimalPlancherel fam hK rho hs hc α := by
  obtain ⟨er, her⟩ := minimal_lineChart fam α hα
  let hi := fam.isIso_subgroupMultiplication_levi_radical B
  have hπ := levi_comp_leviRetraction (fam.l B) (fam.iU B) (fam.isUnipotentRadical B).1.isNormal
  obtain ⟨c, hw, hne⟩ := minimalReflection_parameter fam α hπ
  refine ⟨er, her, ?_⟩
  exact linePlancherel (fam.standardPresentation B) (fam.isSplitTorus_splitComponent B)
    fam.isSplitTorus_torus fam.connectedReductive (hK B) rho hs hc er _ _ (bot_minimal fam)
    (fam.isUnipotentRadical B) hi hπ hN hr hk hspan c hw hne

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

/-- The upper triangular Borel of GL₂ gives the full continuous row diagonal
in a single coroot coordinate, with the simple reflection and the identity. -/
theorem borelPlancherel [Fintype (relativeWeylGroup (𝓕).i)]
    {d : ℕ} (hs : SmoothOfRelativeDimension d (GLG).X.hom)
    (hc : AdelicDifferentialCommutator F GLG hs) :
    MinimalPlancherel (𝓕) (isIwasawaCompact_p F 2) std hs hc (borelRoot F) := by
  have hr : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (GLG).X.left)
    infer_instance
  exact minimalPlancherel (𝓕) (isIwasawaCompact_p F 2) std hs hc (borelRoot F)
    (borelRoot_unique F) (by decide) hr (standardCompactPoints_isMaximalCompact F 2)
    (discrete_orthogonal_eq_borel F hs hc)

/-- Existence with all auxiliary geometric choices made. -/
theorem exists_borelPlancherel :
    ∃ (_ : Fintype (relativeWeylGroup (𝓕).i)) (d : ℕ) (hs : SmoothOfRelativeDimension d (GLG).X.hom)
      (hc : AdelicDifferentialCommutator F GLG hs),
      MinimalPlancherel (𝓕) (isIwasawaCompact_p F 2) std hs hc (borelRoot F) := by
  have := ArthurRelative.finite_relativeWeylGroup (𝓕).connectedReductive (𝓕).maximalSplit
  let _ : Fintype (relativeWeylGroup (𝓕).i) := Fintype.ofFinite _
  obtain ⟨d, hs⟩ := (isConnectedReductive_generalLinear F (Fin 2)).exists_smoothOfRelativeDimension
  have hc := adelicDifferentialCommutator_of_smooth F GLG hs
  exact ⟨inferInstance, d, hs, hc, borelPlancherel F hs hc⟩

end GLTwo
end Langlands.KazhdanPatterson.RankTwoMoments
