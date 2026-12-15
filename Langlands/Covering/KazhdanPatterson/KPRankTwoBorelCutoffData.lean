import Langlands.Covering.KazhdanPatterson.KPRankTwoCutoffData

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
section GLTwo
open Langlands.Aubert.General.RepresentedParabolic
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

/-- The empty standard index for the upper triangular Borel of GL₂. -/
def borelTruncationIndex : ArthurTruncation.StandardIndex (𝓕).connectedReductive (𝓕).maximalSplit (𝓕).ν :=
  ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩

omit [NumberField F] in
theorem borelTruncationIndex_roots : (borelTruncationIndex F).roots = ∅ := Finset.coe_empty

/-- Truncation and cutoff data for the same standard representation and coroot of GL₂. -/
theorem exists_borelCutoffData :
    ∃ (d : ℕ) (hs : SmoothOfRelativeDimension d (GLG).X.hom)
      (hc : AdelicDifferentialCommutator F GLG hs),
      Nonempty (CentreChart (F := F) (i := (𝓕).i)) ∧
      RankOneCutoffData (𝓕).connectedReductive (𝓕).maximalSplit (𝓕).coroots
        (borelTruncationIndex F) std hs hc (borelRoot F).val := by
  obtain ⟨_, d, hs, hc, _⟩ := exists_borelPlancherel F
  have hr : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (GLG).X.left)
    infer_instance
  refine ⟨d, hs, hc, exists_centreChart (𝓕).connectedReductive (𝓕).maximalSplit, ?_⟩
  exact rankOneCutoffData (𝓕).connectedReductive (𝓕).maximalSplit (𝓕).generic
    (borelTruncationIndex F) std hs hc (borelRoot F) (borelRoot_unique F)
    (borelTruncationIndex_roots F) (by decide) hr

end GLTwo
end Langlands.KazhdanPatterson.RankTwoMoments
