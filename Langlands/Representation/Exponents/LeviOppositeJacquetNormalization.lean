import Langlands.Representation.Exponents.LeviJacquetCompletionNormalization
import Langlands.Representation.Exponents.LeviJacquetContragredientDynamic
import Langlands.Representation.Exponents.LeviJacquetContragredientStructure
import Langlands.Representation.Geometric.RepresentedGeometricLemmaHaarCharacters
import Langlands.Representation.Category.Twist
import Langlands.Representation.Jacquet.StandardDynamicConstantTerm
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.OppositeParabolicUniquenessProof
import Langlands.GroupScheme.Dynamic.LeviAdjointDeterminantReciprocityProof

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k] [TopologicalSpace k] [T2Space k]
  {G P Pbar M N Nbar : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance oppositeNormalizationPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  [ValuativeRel k] [IsNonarchimedeanLocalField k]

set_option maxHeartbeats 1000000 in
theorem leviInducingHalfCharacter_eq_oppositeInverseHalf (hG : IsConnectedReductive G)
    (p : P ⟶ G) (m : M ⟶ P) (n : N ⟶ P)
    (hp : IsParabolicSubgroup p) (hm : IsRationalLeviSubgroup m)
    (hn : LeviSubgroup.IsGeometricUnipotentRadical n)
    (pbar : Pbar ⟶ G) (mbar : M ⟶ Pbar) (nbar : Nbar ⟶ Pbar)
    (hpbar : IsParabolicSubgroup pbar) (hmbar : IsRationalLeviSubgroup mbar)
    (hnbar : LeviSubgroup.IsGeometricUnipotentRadical nbar)
    (hP : mbar ≫ pbar = m ≫ p)
    (hPP : pointImage p ⊓ pointImage pbar = pointImage (m ≫ p)) :
    letI := leviPointTopology m hm
    (leviInducingHalfCharacter p m n hp hn hm).toMonoidHom =
      (HaarModulus.closedInverseHalfCharacter (pointImage (nbar ≫ pbar))
        (isClosed_pointImage_comp pbar nbar hpbar.isClosedSubgroup hnbar.1.isClosedSubgroup)
        (pointImage (mbar ≫ pbar)) (pointImage_le_normalizer pbar mbar nbar hnbar)).comp
          (leviPointsEquiv pbar mbar hpbar hmbar).toMonoidHom := by
  let := leviPointTopology m hm
  apply MonoidHom.ext
  intro point
  obtain ⟨χ, hPχ, hMχ⟩ :=
    DynamicLeviConjugacy.exists_cocharacter_parabolic_levi parabolicDynamic
      dynamicGeometricUnipotentRadical hG hp hm
  have hN := pointImage_radical_eq_dynamic dynamicGeometricUnipotentRadical hG χ hp hPχ hn
  have hM : pointImage (m ≫ p) = (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    rw [pointImage_eq_range_carrier, hMχ]
  have hNbar := pointImage_opposite_radical_eq_dynamic parabolicDynamic
    oppositeDynamicParabolicUniqueness hG χ m hPχ hMχ hpbar hmbar hnbar hP hPP
  let sourcePoint := leviPointsEquiv p m hp hm point
  let oppositePoint := leviPointsEquiv pbar mbar hpbar hmbar point
  have hpoint : (oppositePoint : rationalPoints G) = sourcePoint := by
    simp only [oppositePoint, sourcePoint, leviPointsEquiv_apply_coe, hP]
  let hclosed := isClosed_pointImage_comp p n hp.isClosedSubgroup hn.1.isClosedSubgroup
  let hclosedbar :=
    isClosed_pointImage_comp pbar nbar hpbar.isClosedSubgroup hnbar.1.isClosedSubgroup
  let hnorm := pointImage_le_normalizer p m n hn
  let hnormbar := pointImage_le_normalizer pbar mbar nbar hnbar
  have hnormbar' : pointImage (m ≫ p) ≤
      Subgroup.normalizer (pointImage (nbar ≫ pbar) : Set (rationalPoints G)) := by
    rw [← hP]
    exact hnormbar
  have hreciprocal := RationalPointFamily.dynamicOppositeHaarReciprocity_of_leviAdjoint
    Dynamic.leviAdjointDeterminantReciprocity hG χ _ _ _ hNbar hM hN
    hclosedbar hclosed hnormbar' hnorm sourcePoint
  have hcharacter := Jacquet.closedRestrictCharacter_congr rfl hclosedbar hclosedbar
    hnormbar hnormbar' hpoint
  have hopposite :
      HaarModulus.closedInverseHalfCharacter _ hclosedbar _ hnormbar oppositePoint =
        HaarModulus.closedInverseHalfCharacter _ hclosedbar _ hnormbar' sourcePoint := by
    simp only [HaarModulus.closedInverseHalfCharacter, Jacquet.inverseHalfCharacter,
      Jacquet.complexCharacter, Jacquet.positiveHalfCharacter, MonoidHom.inv_apply,
      MonoidHom.comp_apply, hcharacter]
  have hproduct := closedInverseHalfCharacter_mul_eq_one_of_closedRestrictCharacter
    _ _ _ hclosedbar hclosed hnormbar' hnorm sourcePoint hreciprocal
  rw [← hopposite] at hproduct
  change (HaarModulus.closedInverseHalfCharacter _ hclosed _ hnorm sourcePoint)⁻¹ =
    HaarModulus.closedInverseHalfCharacter _ hclosedbar _ hnormbar oppositePoint
  exact (eq_inv_of_mul_eq_one_left (Units.ext hproduct)).symm

set_option maxHeartbeats 1000000 in
def leviOppositeJacquetNormalizationIso (hG : IsConnectedReductive G)
    (p : P ⟶ G) (m : M ⟶ P) (n : N ⟶ P)
    (hp : IsParabolicSubgroup p) (hm : IsRationalLeviSubgroup m)
    (hn : LeviSubgroup.IsGeometricUnipotentRadical n)
    (pbar : Pbar ⟶ G) (mbar : M ⟶ Pbar) (nbar : Nbar ⟶ Pbar)
    (hpbar : IsParabolicSubgroup pbar) (hmbar : IsRationalLeviSubgroup mbar)
    (hnbar : LeviSubgroup.IsGeometricUnipotentRadical nbar)
    (hmulbar : IsIso (subgroupMultiplication mbar nbar))
    (hP : mbar ≫ pbar = m ≫ p)
    (hPP : pointImage p ⊓ pointImage pbar = pointImage (m ≫ p)) :
    letI := leviPointTopology m hm
    leviJacquetFunctor.{u, v} pbar mbar nbar hpbar hnbar hmbar hmulbar ≅
      leviUnnormalizedJacquetFunctor pbar mbar nbar hpbar hnbar hmbar ⋙
        SmoothRep.twistFunctor (leviInducingHalfCharacter p m n hp hn hm).toMonoidHom
          (leviInducingHalfCharacter p m n hp hn hm).isOpen_ker := by
  letI := leviPointTopology m hm
  refine NatIso.ofComponents (fun π => SmoothRep.mkIso (equivOfRepresentationEq (by
    change ((leviJacquetFunctor pbar mbar nbar hpbar hnbar hmbar hmulbar).obj π).representation =
      twist (leviInducingHalfCharacter p m n hp hn hm).toMonoidHom
        ((leviUnnormalizedJacquetFunctor pbar mbar nbar hpbar hnbar hmbar).obj π).representation
    rw [leviJacquetFunctor_obj_representation_twist,
      leviInducingHalfCharacter_eq_oppositeInverseHalf hG p m n hp hm hn
        pbar mbar nbar hpbar hmbar hnbar hP hPP]))) ?_
  intro π σ f
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  rfl

end Langlands.Aubert.General.RepresentedParabolic
