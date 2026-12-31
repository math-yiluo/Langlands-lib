import Langlands.GroupScheme.ZExtensionQuasiSplit
import Langlands.GroupScheme.Reductive.AdjointParabolicPreimage
import Langlands.GroupScheme.Rational.QuotientParabolicImageProof
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.FppfQuotientComparison

/-! # Geometric Borels in central fppf extensions -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

namespace RelativeRoot.IsFppfQuotient

variable {S S' : Scheme.{u}} {H G Z : GroupScheme S} {i : Z ⟶ H} {p : H ⟶ G}

/-- Base change with the kernel still presented by the given homomorphism. -/
theorem baseChange_range (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (b : S' ⟶ S) :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range ((GroupScheme.baseChange b).map i))
      ((GroupScheme.baseChange b).map p) := by
  rw [SubgroupFunctor.range_baseChangeHom]
  exact hq.baseChange b

/-- Centrality of a presented kernel implies centrality of the kernel inclusion. -/
theorem central_kernel_of_range (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hc : IsCentral i) : IsCentral (kernelι p) := by
  rw [isCentral_iff_range_le_center, hq.2.2.2]
  exact (isCentral_iff_range_le_center i).mp hc

end RelativeRoot.IsFppfQuotient

variable {k : Type u} [Field k] {H G Z : GroupScheme (Spec (CommRingCat.of k))}

/-- For a central fppf quotient of connected reductive groups, quasi-splitness
is equivalent on the source and target. -/
theorem isQuasiSplit_iff_of_centralFppfQuotient (hH : IsConnectedReductive H)
    (hG : IsConnectedReductive G) {i : Z ⟶ H} {p : H ⟶ G} (hc : IsCentral i)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p) :
    IsQuasiSplit H ↔ IsQuasiSplit G := by
  have := hH.isAffineHom
  have := hH.smooth
  have := hH.connectedSpace
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  constructor
  · intro h
    obtain ⟨B, j, hj⟩ := h.exists_isGeometricBorelSubgroup
    have : Smooth B.X.hom := hj.1.smooth
    have : ConnectedSpace B.X.left := hj.1.connectedSpace
    have : IsAffineHom B.X.hom := hj.1.isClosedSubgroup.isAffineHom
    obtain ⟨I, t, f, ht, hfac, _, hsurj, _, _, hs, _, _⟩ := HomImage.exists_image (j ≫ p)
    exact ⟨hG, I, t, (quotientParabolicImage k H G p hq.1 hq.2.1 B I j t f ht hs
      hsurj hfac.symm).2 hj⟩
  · intro h
    obtain ⟨B, j, hj⟩ := h.exists_isGeometricBorelSubgroup
    let t := SubgroupPreimage.inclusion p j
    have ht : IsClosedSubgroup t := SubgroupPreimage.isClosedSubgroup p j hj.1.isClosedSubgroup
    refine ⟨hH, SubgroupPreimage.groupScheme p j, t,
      isGeometricBorelSubgroup_of_baseChange_toAlgebraicClosure ?_ ht⟩
    let b := toAlgebraicClosure k
    let F := GroupScheme.baseChange b
    have hb := hq.baseChange_range b
    have hGb : IsConnectedReductive (F.obj G) := hG.baseChange_toAlgebraicClosure
    have := hGb.smooth
    have := hGb.isAffineHom
    have := hGb.connectedSpace
    have : Flat (F.map p).hom.hom.left := hb.1
    have : Surjective (F.map p).hom.hom.left := hb.2.1
    have : LocallyOfFinitePresentation (F.map p).hom.hom.left := hb.2.2.1
    exact AdjointParabolicPreimage.isBorelSubgroup_of_range_eq_comap
      hH.baseChange_toAlgebraicClosure (F.map p) (hb.central_kernel_of_range (hc.baseChange b))
      (F.map j) hj.2 (F.map t) (ht.baseChange b) (by
        rw [SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.range_baseChangeHom,
          SubgroupPreimage.range_inclusion, SubgroupFunctor.comap_baseChange])

/-- Quasi-splitness lifts along a given z-extension. -/
theorem zExtensionQuasiSplit : ZExtensionQuasiSplitStatement.{u} := by
  intro F _ G z
  have hz := z.isZExtension
  exact (isQuasiSplit_iff_of_centralFppfQuotient hz.source_reductive hz.target_reductive
    hz.central hz.quotient).mpr

end Langlands.GroupScheme
