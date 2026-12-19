import Langlands.Endoscopy.Weighted.CentralizerCover
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelStatement
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport

/-! # The simply connected cover of the connected centralizer, from the cover of a model -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w

attribute [local instance] twistedHeightTopology

/-- The simply connected cover of the connected centralizer, with its reductive model and the
preimage of a Levi subgroup, exists as soon as the simply connected cover of the derived group
of a reductive model has a reductive model with the preimage integral points. -/
theorem centralizerCover_of_reductiveModelSimplyConnectedCover
    (h : ReductiveModelSimplyConnectedCoverStatement.{u}) :
    CentralizerCoverStatement.{u, v, w} := by
  intro F _ _ _ _ G M _ X B U m T H _ _ i j P C L
  have hD : IsConnectedReductive P.D :=
    (C.reductive.isConnectedReductive_algebraMap F).of_iso C.model.genericIso.symm
  obtain ⟨Dd, Cc, d, π, hc⟩ := simplyConnectedDerivedCoverExistence F P.D hD
  obtain ⟨N, hN, hlev⟩ := h C.model C.reductive d π hc
  have hCc : IsAffineHom Cc.X.hom :=
    hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have hDa : IsAffineHom P.D.X.hom := hD.isAffineHom
  have : IsAffine Cc.X.left := isAffine_of_isAffineHom Cc.X.hom
  have : IsAffine P.D.X.left := isAffine_of_isAffineHom P.D.X.hom
  have : IsAffine L.R.X.left := isAffine_of_isAffineHom L.R.X.hom
  have hpb := subgroupIntersection_isPullback (π ≫ d) (L.l ≫ L.p)
  have : IsAffine (subgroupIntersection (π ≫ d) (L.l ≫ L.p)).X.left :=
    IsAffine.of_isPullback (subgroupIntersection_isPullback_scheme (π ≫ d) (L.l ≫ L.p))
  have : IsClosedImmersion L.l.hom.hom.left := L.isLevi.isClosedSubgroup
  have : Mono L.l.hom.hom := Over.mono_of_mono_left _
  have : Mono L.p.hom.hom := L.isParabolic.mono
  have hmono : Mono (L.l ≫ L.p).hom.hom := by
    change Mono (L.l.hom.hom ≫ L.p.hom.hom)
    infer_instance
  exact ⟨{
    derived := Dd
    d := d
    cover := Cc
    affine := hCc
    πD := π
    isCover := hc
    model := N
    reductive := hN
    level := hlev
    leviSc := subgroupIntersection (π ≫ d) (L.l ≫ L.p)
    leviAffine := isAffineHom_of_isAffine _
    iR := subgroupIntersectionFst (π ≫ d) (L.l ≫ L.p)
    representsR := by
      refine ⟨⟨fun a b hab => hpb.hom_ext hab ?_⟩,
        range_subgroupIntersectionFst_eq_comap (π ≫ d) (L.l ≫ L.p)⟩
      rw [← cancel_mono (L.l ≫ L.p).hom.hom, Category.assoc, Category.assoc, ← hpb.w,
        reassoc_of% hab]
    πR := subgroupIntersectionSnd (π ≫ d) (L.l ≫ L.p)
    leviMap := (subgroupIntersection_condition (π ≫ d) (L.l ≫ L.p)).symm }⟩

end Langlands.Endoscopy.Weighted
