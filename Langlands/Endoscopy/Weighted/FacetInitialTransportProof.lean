import Langlands.Endoscopy.Weighted.FacetTransportProof
import Langlands.Endoscopy.Weighted.PinnedWordSignGroup
import Langlands.Endoscopy.Weighted.PinnedLiftGalois
import Langlands.Endoscopy.Weighted.KostantLiftGalois
import Langlands.Endoscopy.Weighted.LeviHeightProof
import Langlands.GroupScheme.Torus.SplittingAssembly

/-! # The common transport of paired normalizer products

This module proves `PinnedTransportStatement`: compatible expansions in the same simple words
on matched initial pinnings realize a single transport. The reduction
`pinnedTransport_of` needs the integral sign comparison of word images of pinned root vectors
(`PinnedWordSign.pinnedWordSign`) and the Galois transport of pinned simple lifts on each side
(`pinnedLiftGalois`, obtained from `KostantGalois.point_simpleLift` with unit coefficients). -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme

universe i x y r u v

/-- Coefficient transport by an automorphism preserving a Galois pinning carries the pinned
lift of a simple reflection to the pinned lift at the image simple root. -/
theorem pinnedLiftGalois : PinnedLiftGaloisStatement.{u} := by
  intro F _ M _ _ P m hw σ h a
  have : IsAffine P.torus.toGrp.X.left :=
    SplittingAssembly.isAffine_of_isTorus _ (LeviHeightProof.isTorus_torus P)
  have : IsAffineHom P.torus.toGrp.X.hom := inferInstance
  exact KostantGalois.point_simpleLift P m σ h hw (fun _ _ _ => rfl) a _ rfl

/-- **The common transport of paired normalizer products.** -/
theorem pinnedTransport : PinnedTransportStatement.{i,x,y,r,u,v} :=
  pinnedTransport_of PinnedWordSign.pinnedWordSign pinnedLiftGalois pinnedLiftGalois

end Langlands.Endoscopy.Weighted.Facet
