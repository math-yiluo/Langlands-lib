import Langlands.Endoscopy.Global.ZExtensionUnramified
import Langlands.Endoscopy.Global.InducedTorusProductUnramifiedProof
import Langlands.GroupScheme.ZExtensionQuasiSplitProof
import Langlands.GroupScheme.Rational.SplitTorusFppfImage
import Langlands.GroupScheme.Rational.TorusDerivedCentralRank
import Langlands.GroupScheme.Torus.CentralExtensionSplit
import Langlands.GroupScheme.Torus.CentralSurjectionMaximalImage
import Langlands.GroupScheme.Torus.RelativeCentralQuotientPreimage
import Langlands.GroupScheme.SubgroupPreimageQuotient
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-! # Unramifiedness in central extensions by tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] {H G Z : GroupScheme (Spec (CommRingCat.of k))}
  {i : Z ⟶ H} {p : H ⟶ G}

/-- A split maximal torus has split maximal image under a central fppf quotient. -/
theorem HasSplitMaximalTorus.of_centralFppfQuotient (hs : HasSplitMaximalTorus H)
    (hH : IsConnectedReductive H) (hG : IsConnectedReductive G) (hc : IsCentral i)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p) :
    HasSplitMaximalTorus G := by
  obtain ⟨T, t, hT, ht⟩ := hs
  have := hG.isAffineHom
  let I := hT.fppfImage (t ≫ p)
  refine ⟨I.torus, I.inclusion, I.isSplitSubtorus.1, ?_⟩
  exact @IsMaximalTorus.image_of_centralFppfHom k _ H G T I.torus t ht p hH hG
    hq.1 hq.2.1 hq.2.2.1 (hq.central_kernel_of_range hc) I.inclusion
    I.isSplitSubtorus.2 I.isSplitSubtorus.1.isTorus I.projection
    I.flat I.surjective I.locallyOfFinitePresentation I.factorization

open SubgroupPreimage in
/-- The inverse image of a split maximal torus under a central quotient by a
split torus is split and maximal. -/
theorem HasSplitMaximalTorus.lift_of_splitTorusKernel (hs : HasSplitMaximalTorus G)
    (hH : IsConnectedReductive H) (hG : IsConnectedReductive G) (hz : IsSplitTorus Z)
    (hi : IsClosedSubgroup i) (hc : IsCentral i)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p) :
    HasSplitMaximalTorus H := by
  have := hH.smooth
  have := hH.isAffineHom
  have := hG.smooth
  have := hG.isAffineHom
  have : Mono i.hom.hom := hi.mono_overHom
  have : Flat p.hom.hom.left := hq.1
  have : Surjective p.hom.hom.left := hq.2.1
  obtain ⟨T, t, ⟨I, hI, ⟨eT⟩⟩, ht⟩ := hs
  obtain ⟨J, hJ, ⟨eZ⟩⟩ := hz
  have : Mono t.hom.hom := ht.2.1.mono_overHom
  have : IsAffine (groupScheme p t).X.left := by
    have : IsAffineHom (groupScheme p t).X.hom := SubgroupPreimage.isAffineHom p t ht.2.1
    exact isAffine_of_isAffineHom (groupScheme p t).X.hom
  have hP : IsSplitTorus (groupScheme p t) :=
    CentralExtensionHopfSpec.isSplitTorus_of_split eZ eT (quotientKernelInclusion p t i hq)
      (isClosedSubgroup_quotientKernelInclusion p t i hq hi ht.2.1)
      (isCentral_quotientKernelInclusion p t i hq hc) (projection p t)
      (isFppfQuotient_projection_of_kernel p t i hq)
  have hPr := hP.isTorus.isRelativeTorus
  have hm := isFibrewiseMaximalTorus_of_isRelativeTorus hG.isReductive p T t
    ht.1.isRelativeTorus ht.2.1 ht.isFibrewiseMaximalTorus hPr
  refine ⟨hPr.commGroupScheme, inclusion p t, hP, ?_⟩
  exact IsMaximalTorus.of_baseChange (T := hPr.commGroupScheme) (K := k)
    (SubgroupPreimage.isClosedSubgroup p t ht.2.1) (hm.fieldPoint (algebraBaseMap k k))

/-- Splitting of a connected reductive group in a central extension by a torus
is equivalent to splitting of both the quotient and the torus. -/
theorem hasSplitMaximalTorus_iff_of_centralTorusKernel
    (hH : IsConnectedReductive H) (hG : IsConnectedReductive G) (hZ : IsTorus Z)
    (hi : IsClosedSubgroup i) (hc : IsCentral i)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p) :
    HasSplitMaximalTorus H ↔ HasSplitMaximalTorus G ∧ IsSplitTorus Z := by
  constructor
  · intro hs
    exact ⟨hs.of_centralFppfQuotient hH hG hc hq,
      hZ.isSplitTorus_of_central_closed_in_split_reductive hH hs i hi hc⟩
  · rintro ⟨hs, hz⟩
    exact hs.lift_of_splitTorusKernel hH hG hz hi hc hq

end Langlands.GroupScheme

namespace Langlands.Stabilization.Conventions

open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable

/-- The local criterion for any given central fppf extension by a torus. -/
theorem groupUnramified_iff_of_centralTorusKernel {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {H G Z : GroupScheme (Spec (CommRingCat.of K))} {i : Z ⟶ H} {p : H ⟶ G}
    (hH : IsConnectedReductive H) (hG : IsConnectedReductive G) (hZ : IsTorus Z)
    (hi : IsClosedSubgroup i) (hc : IsCentral i)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p) :
    groupUnramified H ↔ groupUnramified G ∧ groupUnramified Z := by
  let L := inertiaFixedField K
  let b := baseMap K L
  have hqs := isQuasiSplit_iff_of_centralFppfQuotient hH hG hc hq
  have hs := hasSplitMaximalTorus_iff_of_centralTorusKernel
    (connectedReductiveFieldExtensionStatement K L H hH)
    (connectedReductiveFieldExtensionStatement K L G hG) (hZ.baseChange (K := L))
    (hi.baseChange b) (hc.baseChange b) (hq.baseChange_range b)
  rw [groupUnramified_iff_of_isTorus hZ]
  change (IsQuasiSplit H ∧ HasSplitMaximalTorus (baseChanged K L H)) ↔
    (IsQuasiSplit G ∧ HasSplitMaximalTorus (baseChanged K L G)) ∧ IsSplitTorus (baseChanged K L Z)
  exact (and_congr hqs hs).trans and_assoc.symm

end Langlands.Stabilization.Conventions

namespace Langlands.Endoscopy.Global

open Langlands.Global GroupScheme Stabilization.Geometric Stabilization.Conventions

/-- Specialize the central torus criterion to the completion of a z-extension. -/
theorem zExtensionUnramified : ZExtensionUnramifiedStatement := by
  intro F _ _ G z v
  let K := AtPlace F (.inr v)
  let : ValuativeRel K := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField K := FiniteCompletion.isNonarchimedeanLocalField v
  let b := algebraBaseMap F K
  have hz := z.isZExtension
  exact groupUnramified_iff_of_centralTorusKernel
    (connectedReductiveFieldExtensionStatement F K z.H hz.source_reductive)
    (connectedReductiveFieldExtensionStatement F K G hz.target_reductive)
    (hz.induced.isTorus.baseChange (K := K)) (hz.closed.baseChange b)
    (hz.central.baseChange b) (hz.quotient.baseChange_range b)

end Langlands.Endoscopy.Global
