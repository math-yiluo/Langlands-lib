import Langlands.Endoscopy.Weighted.FacetNormalizerTransfer
import Langlands.Endoscopy.Weighted.FacetNormalizerCarrying
import Langlands.Endoscopy.Weighted.FacetNormalizerDecompositionProof

/-! # Normalizer realizations of cell targets from normalizer representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- Choose an integral normalizer element `m` in the cell of `n`. Both motions
of a representative of `m G_v` also hold for `m` itself, so we can use `m`
as a normalizer realization and compare the two targets by cell equality. -/
theorem normalizerRealization_of_normalizer
    (hA : NormalizerDecompositionStatement.{i,x,y,r,u,w}) :
    NormalizerRealizationStatement.{i,x,y,r,u,w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t₀ t v₀ v N hp hr ht₀ h₀v₀ h₀v ht hv₀ hv
    Y Y₀ Z Z₀ U₀ J U i c n hc
  obtain ⟨H, hH, a, ha, hapt, hnorm⟩ := Y.base.special
  obtain ⟨m, hmN, hmK, hn⟩ := hA hp hr ht hv₀ hv J U H hH a ha hapt hnorm n
  obtain ⟨m', w', hmm', -, hw, hw₀, had, hc', hc₀'⟩ :=
    normalizerCarryingStatement hp hr ht₀ h₀v₀ h₀v ht hv₀ hv U i H hH a ha hapt m hmN hmK
  have hk : m'⁻¹ * m ∈ U.compact.K := by
    simpa only [mul_inv_rev, inv_inv] using U.compact.K.inv_mem hmm'
  have hmc := (U.motion_coset_iff hc' m).mp hk
  have hmc₀ := (U₀.motion_coset_iff hc₀' (rationalPoints.map i.j m)).mp (by
    simpa only [map_mul, map_inv] using i.mem _ hk)
  refine ⟨⟨w', hw, hw₀, had, hmc.gradeMap Y.realizes hv hw Y.f,
      hmc₀.gradeMap Y₀.realizes h₀v hw₀ Y₀.f⟩, m,
    ⟨hmK, hmc.gradedMotion Y.realizes hv hw Y.f, hmc₀.gradedMotion Y₀.realizes h₀v hw₀ Y₀.f⟩,
    ⟨H, hH, a, ha, hapt, hmN⟩, ?_⟩
  exact (J.cell_eq_iff U hc.2.1.carries hmc).1 (J.cell_eq_of_mem U hn)

/-- The target of any realization can be carried by a parabolic point
to the target of a realization by an integral normalizer element. -/
theorem normalizerRealization : NormalizerRealizationStatement.{i,x,y,r,u,w} :=
  normalizerRealization_of_normalizer normalizerDecomposition

end Langlands.Endoscopy.Weighted.Facet
