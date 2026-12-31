import Langlands.Representation.CuspidalInduction.RationalPairs
import Langlands.Representation.CuspidalInduction.RootData
import Langlands.Geometry.Building.ValuationApartmentMetric

import Langlands.GroupScheme.Rational.RootParabolicProper

import Langlands.GroupScheme.Rational.GeometricUnipotentRadicalComparison
import Langlands.GroupScheme.Reductive.UnipotentFieldExtensionProof
import Langlands.GroupScheme.Absolute.DynamicParabolicRecognition
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof
import Langlands.GroupScheme.Rational.ReflectionNegation
import Langlands.GroupScheme.Rational.RelativeRootSystemProof

/-! For each nonzero vector of the reduced real apartment the
root-generated positive subgroup is an actual proper geometric
unipotent radical in the sense of the cuspidality condition. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}


open AffineRootSystem ValuationBuildingData
open Langlands.GroupScheme.RealTorusSpace
open scoped NNReal
variable {Z : P.CentralizerFiltration} (A : RootData Z)
open Cover

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom] in
theorem iso_full {H : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ G) [IsIso f] :
    SubgroupFunctor.range f = ⊤ := by
  simpa only [asIso_hom,Category.comp_id,SubgroupFunctor.range_id] using
    SubgroupFunctor.range_iso_comp (asIso f) (𝟙 G)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem geometric_radical (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (proper : Dynamic.parabolic χ ≠ ⊤) :
    ProperPair G ((Dynamic.parabolic χ).carrier (Over.mk (𝟙 _)))
      ((Dynamic.unipotent χ).carrier (Over.mk (𝟙 _))) := by
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let p := Dynamic.Affine.parabolicHom χ
  have : IsAffineHom (Dynamic.Affine.parabolicScheme χ).X.hom :=
    (Dynamic.Affine.isClosedSubgroup_parabolicHom χ).isAffineHom
  let u := Dynamic.Affine.unipotentHom χ
  have hp : (Dynamic.parabolic χ).IsRepresentedBy p := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hu : (Dynamic.unipotent χ).IsRepresentedBy u := Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have le : SubgroupFunctor.range u ≤ Dynamic.parabolic χ := by
    rw [hu.2]
    exact Dynamic.unipotent_le_parabolic χ
  let n := hp.factorHom u le
  have factor : n ≫ p = u := hp.factorHom_comp u le
  have hn : (Dynamic.unipotent χ).IsRepresentedBy (n ≫ p) := by rw [factor];exact hu
  refine ⟨_,_,p,n,isParabolicSubgroup_of_range_eq_dynamicParabolic hG p
    (Dynamic.Affine.isClosedSubgroup_parabolicHom χ) χ hp.2,?_,?_,?_,?_⟩
  · intro iso
    exact proper (hp.2.symm.trans (iso_full p))
  · exact (dynamicGeometricUnipotentRadical F G hG χ _ _ p n hp hn).leviSubgroup_of_unipotentFieldExtension
      unipotentFieldExtensionStatement
  · rw [← hp.2]
    ext g
    exact SubgroupFunctor.mem_range.symm
  rw [← hn.2]
  ext g
  exact SubgroupFunctor.mem_range.symm

theorem noncentral {v : TranslationSpace P.i} (ne : v ≠ 0) :
    ∃ a : relativeRoots P.i, rootForm P.i a v ≠ 0 := by
  by_contra! h
  apply ne
  apply RootTranslationMetric.coordinates_injective P.i
  ext a
  rw [RootTranslationMetric.coordinates_apply,h,map_zero]
  rfl

theorem Signs.proper {v : TranslationSpace P.i} (ne : v ≠ 0)
    {lam : cocharacterLattice P.S} (s : Signs (P := P) v lam) :
    Dynamic.parabolic (CommGroupScheme.groupHom lam ≫ P.i) ≠ ⊤ := by
  obtain ⟨a,ha⟩ := noncentral (P := P) ne
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have split := P.isMaximalSplitTorus.isSplitSubtorus.1
  have hr := relativeRootSystem F G P.isConnectedReductive P.S P.i
    P.isMaximalSplitTorus
  rcases lt_or_gt_of_ne ha with neg|pos
  · have n := RelativeRoot.negativeParabolic_ne_top P.i split a.property (-lam)
      (by rw [map_neg,neg_pos]; exact (s a).2.mpr neg)
    simpa only [neg_neg] using n
  have hneg := hr.neg_mem_relativeRoots P.i split a.property
  have n := RelativeRoot.negativeParabolic_ne_top P.i split hneg (-lam)
    (by simpa only [map_neg,LinearMap.neg_apply,neg_neg] using (s a).1.mpr pos)
  simpa only [neg_neg] using n

include A in
theorem proper_exit {v : TranslationSpace P.i} (ne : v ≠ 0) :
    positive P.i v ∈ radicals (ProperPair G) := by
  obtain ⟨lam,s⟩ := integral (P := P) v
  rw [A.radical s]
  exact ⟨_, geometric_radical P.isConnectedReductive _ (s.proper ne)⟩

end CuspidalInduction.RootMotion
