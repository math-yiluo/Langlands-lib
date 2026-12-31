import Langlands.Endoscopy.Weighted.FacetSplitAlignment
import Langlands.Endoscopy.Weighted.FacetAlignedOppositeFactor
import Langlands.Endoscopy.Weighted.FacetOppositeFactorFixer
import Langlands.Geometry.Building.BruhatTitsCompletionCertificateProof

/-! # Opposite factors by descent of a split point and its grading -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building Langlands.LocalField
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- The rank-one criterion follows from Galois transport and the full Lie
lattice comparison over the splitting field. The actual building descent
is applied only to the point. -/
theorem oppositeFactorFixer_of_splitLattices
    (hT : KPLieGaloisTransportStatement.{u})
    (hS : FacetTameSplitFullLatticeStatement.{i,x,y,r,u}) :
    OppositeFactorFixerStatement.{i,x,y,r,u} := by
  intro D I R k _ _ F _ _ _ _ A B P W t v N C hp hr hw ht hv H _ a ha hs
  have := ha.isSplitSubtorus.mono
  intro α hα z hz hout p hpair
  obtain ⟨𝔅, hV, hU⟩ := bruhatTitsCompletionCertificate.{u}
  have hP := (hV F C.G C.redG).affineRootSystem.apartmentAxioms
  obtain ⟨g, x, b, hb, hbounded⟩ :=
    exists_aligned_fixer_of_splitLattices hT hS 𝔅 hV hU hp hr hw ht hv ha hs
  exact hbounded.fixes_rightFactor hP b hb α hα z hz hout p hpair

end Langlands.Endoscopy.Weighted.Facet
