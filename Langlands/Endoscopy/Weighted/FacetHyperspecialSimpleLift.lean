import Langlands.Endoscopy.Weighted.FacetHyperspecialSplit
import Langlands.Endoscopy.Weighted.FacetHyperspecialIntegralLift
import Langlands.Endoscopy.Weighted.FacetInitialExpansionProof
import Langlands.Geometry.Building.KPParahoricContractionProof

/-! # Integral simple lifts of a primitive test pinning -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u g
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {S : Set D.I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}

local notation "Ks" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)

attribute [local instance] splitNormedField splitUltrametric splitComplete splitHasExtension
  splitIntegerAlgebra splitScalarTower splitHenselian

/-- **Integral simple lifts.** For a primitive test pinning of an integral Levi datum, and
when two is invertible, the simple lift of each simple root is the image of an integral point
of the hyperspecial model base changed to the valuation ring of the separable closure. -/
theorem TestPinning.exists_integral_simpleLift (C : LocalLevi π ρ S) (hC : C.Integral)
    (a : TestPinning C) (h2 : (2 : Ks) ≠ 0) (j : a.p.base.support) :
    ∃ g ∈ (C.B.baseChange O Ks).integralPoints,
      AffineWeil.sectionsCoeffEquiv Ks
        ((GroupScheme.baseChange (algebraBaseMap F Ks)).obj C.G) g = a.m.simpleLift j := by
  classical
  obtain ⟨I, hI, jt, φ, hjc, hmax, hφ⟩ := exists_integralSplitTorus C hC a
  have hred : IsReductive C.B.group := C.B.isReductive_of_reductive_localField C.redG C.special
  have hNred : IsReductive (C.B.baseChange O Ks).group := hred.baseChange _
  have hprim : ∀ z : Ks, (GenericLie.equiv O _).symm (z • a.p.pinning.rootVector j) ∈
      (C.B.baseChange O Ks).lieLattice ↔ z ∈ (algebraMap O Ks).range := by
    intro z
    have h1 := a.primitive j z
    have hs : z • Lie.kernelBaseChangeLinearEquiv F Ks C.G Ks (a.p.pinning.rootVector j) =
        Lie.kernelBaseChangeLinearEquiv F Ks C.G Ks (z • a.p.pinning.rootVector j) :=
      (map_smul _ z _).symm
    rw [hs, mem_geometricLattice_iff_split, integers_iff, LocalModel.extendedLie,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h1
    exact h1
  obtain ⟨hpos, hneg⟩ := PinnedOrbit.kostantRootPoints_mem_integralPoints
    (C.B.baseChange O Ks) hNred jt hjc hmax a.p.toSplitPinning
    (CommGroupScheme.isoOfGroupIso (T := splitTorus.commGroupScheme _ I) φ) (by exact hφ) h2
    a.m j hprim
  refine ⟨LocalSplitCell.weylPoint (a.m.pos j) (a.m.neg j), ?_, ?_⟩
  · rw [Geometry.Building.SplitIntegralPinning.weylPoint_eq_rootPoints]
    have e1 : LocalSplitCell.rootPoint (a.m.pos j) (Over.mk (𝟙 (Spec (CommRingCat.of Ks)))) 1 =
        Geometry.Building.SplitIntegralPinning.fieldRootPoint (a.m.pos j) 1 := by
      rw [Geometry.Building.SplitIntegralPinning.fieldRootPoint, map_one]
    have e2 : LocalSplitCell.rootPoint (a.m.neg j) (Over.mk (𝟙 (Spec (CommRingCat.of Ks)))) (-1) =
        Geometry.Building.SplitIntegralPinning.fieldRootPoint (a.m.neg j) (-1) := by
      rw [Geometry.Building.SplitIntegralPinning.fieldRootPoint, map_neg, map_one]
    rw [e1, e2]
    exact mul_mem (mul_mem hneg hpos) hneg
  · rw [InitialExpansion.simpleLift_eq a.m j h2]
    exact (Geometry.Building.constantPoint_eq_sectionsCoeffEquiv _).symm

end Langlands.Endoscopy.Weighted.Facet
