import Langlands.Endoscopy.Weighted.FacetGeometricPieces
import Langlands.GroupScheme.Reductive.PinnedRigidityProof
import Langlands.GroupScheme.SchemeActionRationalPoints

/-! # Rigidity of split coordinates

An automorphism of the geometric group of split coordinates that fixes every torus point
and every coordinate vector is the identity. It is the identity on the pinned torus
because the torus is reduced and its geometric points determine its morphisms, and its
differential is the identity because the coordinates span the Lie algebra; the rigidity
of pinned automorphisms `Langlands.GroupScheme.pinnedAutomorphismRigidity` concludes. -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Opposite
open scoped CategoryTheory.MonObj

universe i x y r

set_option backward.isDefEq.respectTransparency false

/-- Rigidity of split coordinates: an automorphism of the geometric group fixing every
torus point and every coordinate vector is the identity. -/
theorem splitRigidity : SplitRigidityStatement.{i,x,y,r} := by
  intro D R k _ S α hT hL
  have : IsAffineHom (Functor.obj (GroupScheme.baseChange
      (algebraBaseMap k (AlgebraicClosure k))) S.G).X.hom := by
    change IsAffineHom (Limits.pullback.snd S.G.X.hom (algebraBaseMap k (AlgebraicClosure k)))
    infer_instance
  let p := S.p.toSplitPinning
  let κ := Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) S.G (AlgebraicClosure k)
  let β := Lie.affineBaseChangeEquiv k (AlgebraicClosure k) S.G (AlgebraicClosure k)
  -- The automorphism is the identity on the torus: the split torus is smooth, hence
  -- reduced, so its morphisms to the affine group are determined by rational points.
  have htorus : p.inclusion ≫ α.asIso.hom = p.inclusion := by
    have : Smooth p.torus.toGrp.X.hom := p.isSplitTorus.smooth
    have : IsReduced p.torus.toGrp.X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
        (AlgebraicClosure k) _ p.torus.toGrp.X.hom
    apply Grp.hom_ext
    apply hom_ext_rationalPoints
    intro z
    -- A rational point is a point with coefficients in the algebraic closure.
    let e : (algSpec (CommRingCat.of (AlgebraicClosure k))).obj
        (op (CommAlgCat.of (CommRingCat.of (AlgebraicClosure k)) (AlgebraicClosure k))) ⟶
          Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure k)))) :=
      Over.homMk (𝟙 _) (by simp [algSpec_obj_hom, Algebra.algebraMap_self]; rfl)
    have hz := hT (e ≫ z)
    simp only [SplitChart.autPoints, SplitChart.point, MulEquiv.symm_apply_apply] at hz
    have hz' := congrArg CommaMorphism.left (β.injective hz)
    apply Over.OverMorphism.ext
    simpa [e] using hz'
  -- The differential of the automorphism is the identity, since `S.expand` is onto the
  -- Lie algebra and the base change comparison `κ` is injective.
  have hdiff : ∀ v, Lie.targetMapLinear α.asIso.hom (AlgebraicClosure k) v = v := by
    intro v
    have hv := hL (S.expand.symm (κ v))
    rw [LinearEquiv.apply_symm_apply] at hv
    apply κ.injective
    simpa [SplitChart.autLie, κ] using hv
  -- In particular it fixes the simple-root vectors of the pinning.
  have hσ := pinnedAutomorphismRigidity (AlgebraicClosure k) _ p α.asIso htorus
    (fun a => hdiff (p.pinning.rootVector a))
  exact Aut.ext hσ

end Langlands.Endoscopy.Weighted.Facet
