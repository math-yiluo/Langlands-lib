import Langlands.Representation.CuspidalSupport.BernsteinBlockJacquetFaithfulReduction
import Langlands.Representation.CuspidalSupport.LeviCenterDescent
import Langlands.Representation.Exponents.LeviJacquetContragredientStructure
import Langlands.Representation.Exponents.LeviInductionDualityAdjunction
import Langlands.Representation.Category.FrobeniusChainAdjunction
import Langlands.GroupScheme.Dynamic.OppositeParabolicUniquenessProof
import Langlands.GroupScheme.Dynamic.LeviAdjointDeterminantReciprocityProof

/-! # The opposite Jacquet Hom comparison at an admissible representation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

universe u v

private theorem smoothContragredient_additive {H : Type u}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] :
    (SmoothRep.contragredientFunctor.{0, u, v} (R := ℂ) (G := H)).Additive where
  map_add := by
    intro X Y f g
    apply SmoothRep.hom_ext'
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact map_add φ.val (SmoothRep.hom f.unop x) (SmoothRep.hom g.unop x)

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G P M N : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance admissibleOppositeJacquetPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

set_option maxHeartbeats 800000 in
private def leviJacquetDualIsoAtAdmissible (hG : IsConnectedReductive G)
    (p : P ⟶ G) (m : M ⟶ P) (n : N ⟶ P)
    (hp : IsParabolicSubgroup p) (hm : IsRationalLeviSubgroup m)
    (hn : LeviSubgroup.IsGeometricUnipotentRadical n)
    (hmul : IsIso (subgroupMultiplication m n))
    (O : OppositeLeviParabolicData p m)
    (A : SmoothRep.{0, u, max u v} ℂ (rationalPoints G)) (hA : A.IsAdmissible) :
    letI := leviPointTopology m hm
    haveI := leviPoints_nonarchimedeanGroup p m hp hm
    (leviJacquetFunctor p m n hp hn hm hmul).obj A.contragredient ≅
      ((leviJacquetFunctor O.inclusion O.levi O.unipotent O.isParabolic O.isRadical O.isLevi
        O.multiplication).obj A).contragredient := by
  letI := leviPointTopology m hm
  haveI := leviPoints_nonarchimedeanGroup p m hp hm
  let χ := DynamicLeviConjugacy.parabolicLeviRealizingCocharacter
    parabolicDynamic dynamicGeometricUnipotentRadical hG hp hm
  have hχ := DynamicLeviConjugacy.parabolicLeviRealizingCocharacter_spec
    parabolicDynamic dynamicGeometricUnipotentRadical hG hp hm
  have hN := pointImage_radical_eq_dynamic dynamicGeometricUnipotentRadical hG χ hp hχ.1 hn
  have hM : pointImage (m ≫ p) = (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    rw [pointImage_eq_range_carrier, hχ.2]
  have hO := pointImage_opposite_radical_eq_dynamic parabolicDynamic
    oppositeDynamicParabolicUniqueness hG χ m hχ.1 hχ.2 O.isParabolic O.isLevi O.isRadical
    O.levi_comp O.intersection
  have h : ∃ g : rationalPoints G,
      (∀ a ∈ pointImage (m ≫ p), a * g = g * a) ∧
      Jacquet.HasOppositeIwahoriContractionBasis (pointImage (n ≫ p)) (pointImage (m ≫ p))
        (pointImage (O.unipotent ≫ O.inclusion)) g := by
    rw [hN, hM, hO]
    exact RationalPointFamily.dynamic_exists_central_hasOppositeIwahoriContractionBasis hG χ
  let g := Classical.choose h
  have hcentral := (Classical.choose_spec h).1
  have hbasis := (Classical.choose_spec h).2
  have hNc := isClosed_pointImage_comp p n hp.isClosedSubgroup hn.1.isClosedSubgroup
  have hOc := isClosed_pointImage_comp O.inclusion O.unipotent O.isParabolic.isClosedSubgroup
    O.isRadical.1.isClosedSubgroup
  have hMN := pointImage_le_normalizer p m n hn
  have hMOriginal := pointImage_le_normalizer O.inclusion O.levi O.unipotent O.isRadical
  have hMO : pointImage (m ≫ p) ≤ Subgroup.normalizer (pointImage (O.unipotent ≫ O.inclusion)) :=
    O.levi_comp ▸ hMOriginal
  let D := naturalNormalizedJacquetDualityOfIwahoriContractionsOfReciprocalModulus.{u, max u v}
    _ _ _ hNc hOc hMN hMO g hcentral hbasis (fun x => by
      rw [mul_comm]
      exact RationalPointFamily.dynamicOppositeHaarReciprocity_of_leviAdjoint
        Dynamic.leviAdjointDeterminantReciprocity hG χ _ _ _ hO hM hN hOc hNc hMO hMN x)
  let e := leviPointsEquiv p m hp hm
  let eOpp := leviPointsEquiv O.inclusion O.levi O.isParabolic O.isLevi
  let comparison := CuspidalSupport.jacquetPullbackIsoOfEmbeddedLevi (congrArg pointImage O.levi_comp)
    rfl hOc hOc hMOriginal hMO eOpp e
    (fun x => by simp only [e, eOpp, leviPointsEquiv_apply_coe, O.levi_comp]) A
  exact (SmoothRep.pullbackFunctor e).mapIso (D.iso A hA) ≪≫
    (contragredientPullbackIso e _).symm ≪≫ SmoothRep.contragredientIso comparison

set_option maxHeartbeats 800000 in
/-- For an admissible target `A`, maps from induction along the opposite parabolic correspond
additively to maps into the normalized Jacquet module along `P`. The inducing object is any
smooth representation of the common Levi. -/
def oppositeLeviInductionHomEquivJacquetOfAdmissible (hG : IsConnectedReductive G)
    (p : P ⟶ G) (m : M ⟶ P) (n : N ⟶ P)
    (hp : IsParabolicSubgroup p) (hm : IsRationalLeviSubgroup m)
    (hn : LeviSubgroup.IsGeometricUnipotentRadical n)
    (hmul : IsIso (subgroupMultiplication m n))
    (O : OppositeLeviParabolicData p m)
    (A : SmoothRep.{0, u, max u v} ℂ (rationalPoints G)) (hA : A.IsAdmissible)
    (B : letI := leviPointTopology m hm; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)) :
    ((leviInductionFunctor O.inclusion O.levi O.unipotent O.isParabolic O.isRadical O.isLevi
      O.multiplication).obj B ⟶ A) ≃+
      (B ⟶ (leviJacquetFunctor p m n hp hn hm hmul).obj A) := by
  letI := leviPointTopology m hm
  haveI := leviPoints_nonarchimedeanGroup p m hp hm
  let J := leviJacquetFunctor.{u, max u v} p m n hp hn hm hmul
  let L := leviInductionFunctor.{u, max u v} O.inclusion O.levi O.unipotent O.isParabolic
    O.isRadical O.isLevi O.multiplication
  let adj := leviFirstAdjointnessAdjunction.{u, v} O.inclusion O.levi O.unipotent O.isParabolic
    O.isLevi O.isRadical O.multiplication
  let C := (nonempty_leviInductionContragredientIso.{u, v} hG O.inclusion O.levi O.unipotent
    O.isParabolic O.isLevi O.isRadical O.multiplication).some
  let dualAdjG := SmoothRep.contragredientAdjunction.{0, u, max u v}
    (R := ℂ) (G := rationalPoints G)
  let dualAdjM := SmoothRep.contragredientAdjunction.{0, u, max u v}
    (R := ℂ) (G := rationalPoints M)
  let cofinal := compactOpenCofinal_of_nonarchimedean (rationalPoints G)
  let bidual := SmoothRep.bidualIso cofinal A hA
  let dualJacquet := leviJacquetDualIsoAtAdmissible.{u, v} hG p m n hp hm hn hmul O
    A.contragredient ((SmoothRep.isAdmissible_contragredient_iff cofinal A).mpr hA)
  let transport := J.mapIso bidual ≪≫ dualJacquet
  letI := smoothContragredient_additive.{u, max u v} (H := rationalPoints G)
  letI := smoothContragredient_additive.{u, max u v} (H := rationalPoints M)
  letI : L.Additive := leviInductionFunctor_additive O.inclusion O.levi O.unipotent
    O.isParabolic O.isRadical O.isLevi O.multiplication
  haveI := adj.left_adjoint_additive
  haveI := dualAdjG.left_adjoint_additive
  let chain := (dualAdjM.comp adj.op).ofNatIsoLeft (SmoothRep.contragredientRightOpIso C)
  haveI := chain.left_adjoint_additive
  exact (Linear.homCongr ℂ (Iso.refl (L.obj B)) bidual).toAddEquiv.trans
    ((dualAdjG.homAddEquiv (L.obj B) (Opposite.op A.contragredient)).symm.trans
      ((chain.homAddEquiv B (Opposite.op A.contragredient)).trans
        (Linear.homCongr ℂ (Iso.refl B) transport.symm).toAddEquiv))

end Langlands.Aubert.General.RepresentedParabolic
