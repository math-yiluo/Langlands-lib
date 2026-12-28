import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.Endoscopy.Weighted.CoverAdjointQuotient
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison

/-! # The two finite centers in a coherent family

For Kaletha, *Global rigid inner forms*, §4.3, realize the centers of the
simply connected cover and of the derived group as kernels over the same
adjoint group. This makes their comparison a map of pullbacks.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted.CoverLieMotion
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A simply connected derived cover together with an adjoint quotient. -/
structure CoverDiagram (G : GroupScheme (Spec (CommRingCat.of F))) where
  derived : GroupScheme (Spec (CommRingCat.of F))
  sc : GroupScheme (Spec (CommRingCat.of F))
  adj : GroupScheme (Spec (CommRingCat.of F))
  d : derived ⟶ G
  π : sc ⟶ derived
  p : G ⟶ adj
  cover : IsSimplyConnectedDerivedCover d π
  quotient : IsAdjointQuotient p

namespace CoverDiagram

theorem nonempty (hG : IsConnectedReductive G) : Nonempty (CoverDiagram G) := by
  obtain ⟨D, C, d, π, h⟩ := simplyConnectedDerivedCoverExistence F G hG
  obtain ⟨Q, p, hp⟩ := adjointQuotientExistence F G hG
  exact ⟨D, C, Q, d, π, p, h, hp⟩

variable (B : CoverDiagram G)

abbrev toGroup := B.π ≫ B.d
abbrev scProjection := B.toGroup ≫ B.p
abbrev scCenter := kernelι B.scProjection
abbrev derivedCenter := kernelι (B.d ≫ B.p)
abbrev derivedCenterInGroup := B.derivedCenter ≫ B.d

theorem isogeny : IsCentralIsogeny B.scProjection := cover_isogeny B.cover B.quotient

theorem scAdjoint : IsAdjointQuotient B.scProjection :=
  adjoint_of_isogeny B.isogeny B.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple
    B.quotient.isAdjoint

theorem scCenter_spec : IsSchemeTheoreticCenter B.scCenter := B.scAdjoint.kernelCenter

theorem derivedCenter_spec : IsSchemeTheoreticCenter B.derivedCenter := by
  have := B.quotient.isAdjoint.isSemisimple.isConnectedReductive.isAffineHom
  refine ⟨inferInstanceAs (IsClosedImmersion B.derivedCenter.hom.hom.left), ?_⟩
  unfold derivedCenter
  rw [range_kernelι_comp_eq_comap, B.quotient.kernel_range_eq_center,
    B.cover.isConnectedReductive.center_eq_comap_of_isDerivedSubgroup B.cover.isDerivedSubgroup]

theorem scCenter_finite : IsFinite (kernel B.scProjection).X.hom := B.isogeny.kernel_isFinite

theorem derivedCenter_finite : IsFinite (kernel (B.d ≫ B.p)).X.hom :=
  B.cover.isConnectedReductive.isFinite_derivedCentre B.cover.isDerivedSubgroup B.derivedCenter_spec

theorem derivedCenter_central : IsCentral B.derivedCenterInGroup :=
  B.cover.isConnectedReductive.isCentral_derivedCentre B.cover.isDerivedSubgroup B.derivedCenter_spec

theorem derivedCenter_mono : Mono B.derivedCenterInGroup.hom.hom :=
  mono_derivedCentre B.cover.isDerivedSubgroup B.derivedCenter_spec

/-- Restriction of the simply connected covering map to the center. -/
def centerMap : kernel B.scProjection ⟶ kernel (B.d ≫ B.p) :=
  Limits.pullback.lift (B.scCenter ≫ B.π) (Limits.pullback.snd B.scProjection (kernelUnit B.adj))
    (by
      rw [Category.assoc, ← Category.assoc B.π B.d B.p]
      exact Limits.pullback.condition)

theorem centerMap_comp : B.centerMap ≫ B.derivedCenter = B.scCenter ≫ B.π :=
  Limits.pullback.lift_fst _ _ _

theorem square : B.scCenter ≫ B.toGroup = B.centerMap ≫ B.derivedCenterInGroup := by
  unfold derivedCenterInGroup toGroup
  rw [← Category.assoc B.centerMap, centerMap_comp, Category.assoc]

theorem scProjection_surjective (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] :
    Function.Surjective (B.sc.affinePointsTarget B.scProjection (CommAlgCat.of F K)) :=
  B.scAdjoint.affinePointsTarget_surjective K

theorem scProjection_kernel (K : Type u) [Field K] [Algebra F K]
    (x : B.sc.affinePoints (CommAlgCat.of F K)) :
    B.sc.affinePointsTarget B.scProjection (CommAlgCat.of F K) x = 1 ↔
      x ∈ pointSubgroup K B.scCenter :=
  (mem_range_kernelι_iff B.scProjection x).symm

end CoverDiagram

end Langlands.Endoscopy.Rigid.Global
