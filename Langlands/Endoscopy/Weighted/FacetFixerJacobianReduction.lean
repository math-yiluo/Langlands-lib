import Langlands.Endoscopy.Weighted.FacetFixerJacobian
import Langlands.Endoscopy.Weighted.FacetFixerChartVolume
import Langlands.Endoscopy.Weighted.FacetRegularRadical

/-! # The Jacobian of the radical displacement from the chart volume identity -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory

attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u

/-- The chart volume identity implies the Jacobian of the radical displacement normalized at
the full fixer: the radical chart of the volume identity turns the normalization of `dN` by the
depth-zero lattice into its normalization by the chart image of the fixer, the centralizer of a
regular `l z` is a maximal torus, and `RationalDisplacement.lintegral_displacement_eq` applies. -/
theorem fixerJacobian_of_chartVolume (h : FixerChartVolumeStatement.{i,x,y,r,u}) :
    FixerJacobianStatement.{i,x,y,r,u} := by
  intro D I R k _ _ F _ _ _ _ A B P W t v N hp hr hv C f hC hW ν _ w hw L _ l hl U _ _ u hu du _
    hdu dN _ hdN z hz m φ hφ
  obtain ⟨n, d, c, hd, hhom, hc, hvol⟩ := h hp hr hv C f hC hW ν w hw u hu
  -- `C.radicalLie ν` is `RationalDisplacement.radical ν` up to unfolding a definition
  have : Measure.IsAddHaarMeasure (G := RationalDisplacement.radical ν) dN := ‹_›
  have key := RationalDisplacement.lintegral_displacement_eq C.redG ν l hl u hu z
    (C.exists_maximalTorus_of_regularIn hp hr hz) m
  exact @key _ du _ hdu dN this ⟨n, d, c, hd, hhom, hc, (hvol dN).trans hdN⟩ φ hφ

end Langlands.Endoscopy.Weighted.Facet
