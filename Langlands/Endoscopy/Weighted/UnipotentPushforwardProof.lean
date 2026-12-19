import Langlands.Endoscopy.Weighted.UnipotentPushforwardTriangular
import Langlands.Endoscopy.Weighted.UnipotentBijectionProof

/-! # The unipotent change of variables `u ↦ Ad(u⁻¹) Z - Z` -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace Langlands.Endoscopy.Weighted.UnipotentPushforward

open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie
open GroupScheme.Corepresented.UnipotentPrimitive GroupScheme.IntegralModel.DynamicUnipotent

attribute [local instance] Langlands.Endoscopy.Weighted.unipotentPointTop
  Langlands.Endoscopy.Weighted.lieSpaceTop

/-- **The unipotent change of variables.** The pushforward of the normalized Haar measure of
`U(F)` under `u ↦ Ad(u⁻¹) Z - Z` is `|det(ad Z | 𝔲)|⁻¹` times the normalized Haar measure of
`𝔲`. -/
theorem unipotentPushforward : UnipotentPushforwardStatement.{u} := by
  refine unipotentPushforwardStatement_of_coordinates unipotentBijection ?_
  intro F _ _ _ _ G _ _ hG M hspecial χ _ _ z hu
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField hG hspecial
  obtain ⟨n, d, y, hd, hhom, hy⟩ := exists_coordinates M χ
  refine ⟨locallyOfFiniteType_of_isConnectedReductive hG, n, d, subgroupCoordinates M χ hy,
    lieCoordinates M χ hy, smul_sub_mem_unipotentLie M χ hy hd hhom z, hd, ?_, ?_, ?_, ?_,
    subgroupCoordinates_preimage_eq_lieCoordinates_preimage M χ hy⟩
  · intro g v w i hw k hk
    exact symm_mul_apply_add_of_mulEquiv hy d hhom hd (subgroupMulEquiv M χ)
      (subgroupCoordinates M χ hy).toEquiv
      (fun h j => subgroupCoordinates_symm_apply M χ hy h j) g v w i hw k hk
  · simp only [lieCoordinates_symm_smul_sub M χ hy hd hhom z]
    exact continuous_commVector M χ hy z
  · intro v w i hw k hk
    simp only [lieCoordinates_symm_smul_sub M χ hy hd hhom z]
    exact commVector_subgroupCoordinates_add M χ hy hd hhom z hu v w i hw k hk
  · intro w i hw k hk
    exact lieCoordinates_symm_ad_eq_zero M χ hy hd hhom z hu w i hw k hk

end Langlands.Endoscopy.Weighted.UnipotentPushforward
