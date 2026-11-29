import Langlands.Geometry.Building.TorusInducedEmbeddingPositiveDepthStatement
import Langlands.GroupScheme.Torus.InducedEmbedding
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Rational.SplitTorusCharacterRestriction
import Langlands.GroupScheme.FiniteTypeMonomorphismProof

/-! # Detection of positive character depths by an induced torus: proof -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

set_option maxHeartbeats 800000 in
/-- Over the maximal unramified extension of a nonarchimedean local field,
every torus admits a closed embedding into an induced torus whose positive
standard subgroups pull back to the geometric character congruences. -/
theorem torusInducedEmbeddingPositiveDepth :
    TorusInducedEmbeddingPositiveDepthStatement.{u} := by
  intro F _ _ _ _ T hT
  obtain ⟨S, i, hS, hi⟩ := hT.exists_mono_inducedTorus T
  let : IsAffine T.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  let : IsAffine S.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS.isTorus
  let base := UnramifiedClosure F
  let sep := SeparableClosure F
  let ω := Langlands.LocalField.algebraicExtensionAddValuation F sep
  let j := CommGroupScheme.groupHom i
  have : Mono j.hom.hom := hi
  refine ⟨S, hS, i, ?_, ?_⟩
  · -- closedness: a scheme monomorphism of smooth affine field groups
    have : Smooth T.toGrp.X.hom := hT.smooth
    have : Smooth S.toGrp.X.hom := hS.isTorus.smooth
    exact finiteTypeMonomorphism.{u} base T.toGrp S.toGrp j
  · intro r hr
    let jSep := (GroupScheme.baseChange (baseMap base sep)).map j
    have : Mono jSep.hom.hom.left := by
      change Mono (((Over.pullback (baseMap base sep)).map j.hom.hom).left)
      infer_instance
    let LT := localTorusSplittingData F T hT
    let LS := localTorusSplittingData F S hS.isTorus
    have ht := LT.splits.baseChange_fieldTower base LT.L sep T.toGrp
    have hs := LS.splits.baseChange_fieldTower base LS.L sep S.toGrp
    rw [localTorusFiltration_eq_of_splitting F LS.L S hS.isTorus LS.splits,
      localTorusFiltrationAtSplitting_eq_geometric_of_induced F LS.L S LS.splits hS hr]
    apply le_antisymm
    · intro x hx
      change rationalPoints.map j x ∈ extendedCharacterCongruence base sep ω S.toGrp r at hx
      change x ∈ extendedCharacterCongruence base sep ω T.toGrp r
      rw [mem_extendedCharacterCongruence, rationalExtend_map, mem_characterCongruence] at hx
      rw [mem_extendedCharacterCongruence, mem_characterCongruence]
      intro χ
      obtain ⟨ψ, rfl⟩ := ht.characterRestrict_surjective_of_mono hs jSep χ
      rw [rationalCharacterEval_characterRestrict]
      exact hx ψ
    · exact Subgroup.map_le_iff_le_comap.mp
        (map_extendedCharacterCongruence_le base sep ω T.toGrp j r)

end Langlands.Geometry.Building
