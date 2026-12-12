import Langlands.BaseChange.Unitary.RationalBorelModelIntegralPair
import Langlands.GroupScheme.Adjoint.ReductiveRelativeExistenceStatement
import Langlands.GroupScheme.Adjoint.RelativeExistenceProof
import Langlands.GroupScheme.Adjoint.SourceIsomorphismTransport
import Langlands.GroupScheme.IntegralModel.OfReductive
import Langlands.GroupScheme.Rational.QuotientParabolicImageProof
import Langlands.GroupScheme.Rational.TorusQuotientRadicalDescent
import Langlands.GroupScheme.RelativeLevi.AdjointBorelExtensionGeometry
import Langlands.GroupScheme.Torus.CentralSurjectionMaximalImage

/-! # The integral adjoint image of a rational Borel pair -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry Langlands.GroupScheme
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
  {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}

/-- The actual adjoint quotient of the integral group and the compatible
quotients of its integral Borel and maximal torus. -/
structure IntegralAdjointPair (M : RationalBorelModel k B) where
  group : GroupScheme (Spec (CommRingCat.of ↥𝒪[k]))
  quotient : M.model.group ⟶ group
  isQuotient : IsRelativeAdjointQuotient quotient
  extension : RelativeLevi.AdjointBorelExtensionData M.integralBorelMap.hom
    quotient isQuotient.innerAction M.integralTorus M.integralTorusToBorel

/-- Choose the adjoint quotient and take the Borel and maximal-torus images in it. -/
def integralAdjointPair (M : RationalBorelModel k B) : M.IntegralAdjointPair :=
  Classical.choice (show Nonempty M.IntegralAdjointPair from by
    obtain ⟨A, q, hq⟩ :=
      (ReductiveRelativeAdjointQuotientExistenceStatement.of_affine
        relativeAdjointQuotientExistence) _ M.model.group M.model_reductive
    exact ⟨⟨A, q, hq, M.integralBorelPair.1.adjointBorelExtensionData M.model_reductive
      q hq.isQuotient hq.innerAction hq.innerAction_restrict
      M.integralTorus M.integralTorusToBorel M.integralTorus_isTorus
      M.integralTorus_closed M.integralBorelPair.2⟩⟩)

namespace IntegralAdjointPair

variable {M : RationalBorelModel k B} (D : M.IntegralAdjointPair)

/-- The quotient torus retains the descended commutative group law. -/
abbrev torus : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[k])) :=
  D.extension.torusCommGroup

/-- The quotient of the integral torus by the full centre. -/
abbrev torusQuotient : M.integralTorus ⟶ D.torus :=
  Additive.ofMul D.extension.torus.projection

theorem isTorus : RelativeTorus.IsTorus D.torus.toGrp := by
  let := D.isQuotient.isReductive_target.isAffineHom
  exact D.extension.torus_isTorus M.integralTorus_isTorus

theorem borelSmooth : Smooth D.extension.borel.group.X.hom := by
  let := D.isQuotient.isReductive_target.isAffineHom
  exact D.extension.borel_smooth M.integralTorus_isTorus

theorem borelAffine : IsAffineHom D.extension.borel.group.X.hom := by
  let := D.isQuotient.isReductive_target.isAffineHom
  exact D.extension.borel_isAffineHom

theorem torusSquare :
    (M.integralTorusToBorel ≫ M.integralBorelMap.hom) ≫ D.quotient =
      D.extension.torus.projection ≫ D.extension.torus.inclusion ≫
        D.extension.borel.inclusion := by
  rw [Category.assoc, D.extension.borel.square, ← Category.assoc,
    D.extension.torus.square, Category.assoc]

theorem maximalTorus :
    IsFibrewiseMaximalTorus (T := D.torus)
      (D.extension.torus.inclusion ≫ D.extension.borel.inclusion) := by
  let := D.isQuotient.isQuotient.1
  let := D.isQuotient.isQuotient.2.1
  let := D.isQuotient.isQuotient.2.2.1
  let : Flat (CommGroupScheme.groupHom D.torusQuotient).hom.hom.left :=
    D.extension.torus.flat
  let : Surjective (CommGroupScheme.groupHom D.torusQuotient).hom.hom.left :=
    D.extension.torus.surjective
  let : LocallyOfFinitePresentation (CommGroupScheme.groupHom D.torusQuotient).hom.hom.left :=
    D.extension.torus.locallyOfFinitePresentation
  exact M.integralBorelPair.2.image_of_centralFppfHom D.quotient
    D.isQuotient.isReductive D.isQuotient.isReductive_target D.isQuotient.kernelCenter.isCentral
    _ (D.extension.torus.closed.comp D.extension.borel.closed) D.isTorus
    D.torusQuotient D.torusSquare.symm

theorem borelFieldPoint {K : Type u} [Field K]
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ↥𝒪[k])) :
    IsGeometricBorelSubgroup ((GroupScheme.baseChange b).map D.extension.borel.inclusion) := by
  let F := GroupScheme.baseChange b
  have hG := D.isQuotient.isReductive.isConnectedReductive_baseChange b
  have hA := D.isQuotient.isReductive_target.isConnectedReductive_baseChange b
  let := hG.smooth
  let := hG.isAffineHom
  let := hG.connectedSpace
  let := hA.smooth
  let := hA.isAffineHom
  let := hA.connectedSpace
  let : Smooth D.extension.borel.group.X.hom := D.borelSmooth
  have hb : Smooth (F.obj D.extension.borel.group).X.hom :=
    inferInstanceAs (Smooth (pullback.snd D.extension.borel.group.X.hom b))
  have hp : Surjective (F.map D.extension.borel.projection).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Surjective) b _ D.extension.borel.surjective
  have hq := (D.isQuotient.baseChange b).isQuotient
  have hsquare : F.map M.integralBorelMap.hom ≫ F.map D.quotient =
      F.map D.extension.borel.projection ≫ F.map D.extension.borel.inclusion := by
    rw [← F.map_comp, ← F.map_comp, D.extension.borel.square]
  exact (quotientParabolicImage K _ _ (F.map D.quotient) hq.1 hq.2.1
    _ _ (F.map M.integralBorelMap.hom) (F.map D.extension.borel.inclusion)
    (F.map D.extension.borel.projection) (D.extension.borel.closed.baseChange b)
    hb hp hsquare).2 (M.integralBorelPair.1.fieldPoint D.isQuotient.isReductive b)

theorem relativeBorel : IsRelativeBorelSubgroup D.extension.borel.inclusion := by
  have h (s : Spec (CommRingCat.of ↥𝒪[k])) :=
    D.borelFieldPoint ((Spec (CommRingCat.of ↥𝒪[k])).fromSpecResidueField s)
  exact ⟨⟨D.borelSmooth, D.borelAffine, D.extension.borel.closed.mono_overHom,
    fun s => (h s).isParabolicSubgroup⟩, h⟩

/-- The generic-point map from a valued field to the spectrum of its integers. -/
abbrev fractionBaseMap (F : Type u) [Field F] [ValuativeRel F] :
    Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of ↥𝒪[F]) :=
  Spec.algebraMap ↥𝒪[F] F

local notation "η[" F "]" => fractionBaseMap F

/-- The actual reductive adjoint integral model with its generic fibre. -/
abbrev model : IntegralModel ↥𝒪[k] k ((GroupScheme.baseChange η[k]).obj D.group) :=
  IntegralModel.ofReductive D.group D.isQuotient.isReductive_target

/-- The generic adjoint quotient from the original field group. -/
abbrev genericQuotient : M.group ⟶ (GroupScheme.baseChange η[k]).obj D.group :=
  M.model.genericIso.inv ≫ (GroupScheme.baseChange η[k]).map D.quotient

theorem isGenericQuotient : IsAdjointQuotient D.genericQuotient := by
  have h := (D.isQuotient.baseChange η[k]).precompose M.model.genericIso.symm
  have ha := (D.isQuotient.fieldQuotient η[k]).isAdjoint
  exact isAdjointQuotient_of_fppf_kernel_range _ M.reductive
    ha.isSemisimple.isConnectedReductive ha.center_eq_bot
    h.isQuotient.1 h.isQuotient.2.1 h.isQuotient.2.2.1 h.isQuotient.2.2.2

/-- The generic Borel quotient from the original Borel. -/
abbrev genericBorelQuotient :
    M.borel ⟶ (GroupScheme.baseChange η[k]).obj D.extension.borel.group :=
  M.integralBorel.genericIso.inv ≫ (GroupScheme.baseChange η[k]).map D.extension.borel.projection

/-- The generic torus quotient from the original maximal torus. -/
abbrev genericTorusQuotient :
    M.torus.toGrp ⟶ ((CommGroupScheme.baseChange η[k]).obj D.torus).toGrp :=
  M.torusModel.genericIso.inv ≫ (GroupScheme.baseChange η[k]).map D.extension.torus.projection

theorem genericBorelSquare :
    M.borelMap ≫ D.genericQuotient = D.genericBorelQuotient ≫
      (GroupScheme.baseChange η[k]).map D.extension.borel.inclusion := by
  let F := GroupScheme.baseChange η[k]
  apply (cancel_epi M.integralBorel.genericIso.hom).mp
  change M.integralBorel.genericIso.hom ≫ M.borelMap ≫
      M.model.genericIso.inv ≫ F.map D.quotient = M.integralBorel.genericIso.hom ≫
      (M.integralBorel.genericIso.inv ≫ F.map D.extension.borel.projection) ≫
        F.map D.extension.borel.inclusion
  rw [← Category.assoc M.integralBorel.genericIso.hom M.borelMap,
    ← M.integralBorelMap.generic_comm]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← F.map_comp, ← F.map_comp, D.extension.borel.square]

theorem genericTorusSquare :
    M.torusToBorel ≫ M.borelMap ≫ D.genericQuotient = D.genericTorusQuotient ≫
      (GroupScheme.baseChange η[k]).map D.extension.torus.inclusion ≫
        (GroupScheme.baseChange η[k]).map D.extension.borel.inclusion := by
  let F := GroupScheme.baseChange η[k]
  apply (cancel_epi M.torusModel.genericIso.hom).mp
  change M.torusModel.genericIso.hom ≫ M.torusToBorel ≫ M.borelMap ≫
      M.model.genericIso.inv ≫ F.map D.quotient = M.torusModel.genericIso.hom ≫
      (M.torusModel.genericIso.inv ≫ F.map D.extension.torus.projection) ≫
        F.map D.extension.torus.inclusion ≫ F.map D.extension.borel.inclusion
  calc
    _ = F.map M.torusModelHom.hom ≫ F.map D.quotient := by
      rw [← Category.assoc M.torusToBorel M.borelMap, ← Category.assoc,
        ← M.torusModelHom.generic_comm]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rfl
    _ = F.map (D.extension.torus.projection ≫ D.extension.torus.inclusion ≫
        D.extension.borel.inclusion) :=
      (F.map_comp _ _).symm.trans (congrArg F.map D.torusSquare)
    _ = _ := by simp only [F.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- The generic fibre of the relative radical of the source Borel. -/
abbrev genericRadical :=
  (GroupScheme.baseChange η[k]).obj D.extension.retraction.radical

private theorem isSourceRadical :
    IsUnipotentRadical
      ((GroupScheme.baseChange η[k]).map D.extension.retraction.radicalInclusion) := by
  let S := Spec (CommRingCat.of ↥𝒪[k])
  let s := genericPoint S
  let K := AlgebraicClosure (S.residueField s)
  let e := fractionFieldGenericPointIso (CommRingCat.of ↥𝒪[k]) k
  let c : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    toAlgebraicClosure (S.residueField s) ≫ e.inv
  have hc : c ≫ η[k] = geometricPoint S s := by
    have he : e.hom ≫ S.fromSpecResidueField s = η[k] :=
      fractionFieldGenericPointIso_hom_fromSpecResidueField (CommRingCat.of ↥𝒪[k]) k
    change (toAlgebraicClosure (S.residueField s) ≫ e.inv) ≫
        η[k] =
      toAlgebraicClosure (S.residueField s) ≫ S.fromSpecResidueField s
    rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]
  let i := D.extension.retraction.radicalInclusion
  have hi := D.extension.retraction.isRelativeUnipotentRadical
  let U := D.extension.retraction.radical
  let P := M.integralBorel.group
  let E := Descent.pullbackComparison η[k] c (geometricPoint S s) hc
  have hn : (GroupScheme.baseChange c).map ((GroupScheme.baseChange η[k]).map i) ≫
      (E P).hom = (E U).hom ≫ (GroupScheme.baseChange (geometricPoint S s)).map i :=
    Descent.pullbackComparison_naturality η[k] c (geometricPoint S s) hc i
  have hg := ((hi.geometricFiber s).precomp_iso (E U)).comp_iso (E P).symm
  have hbase : IsUnipotentRadical
      ((GroupScheme.baseChange c).map ((GroupScheme.baseChange η[k]).map i)) := by
    change IsUnipotentRadical
      (((E U).hom ≫ (GroupScheme.baseChange (geometricPoint S s)).map i) ≫
        (E P).inv) at hg
    rw [← hn] at hg
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hg
  let φ : CommRingCat.of k ⟶ CommRingCat.of K := Spec.preimage c
  let a : Algebra k K := φ.hom.toAlgebra
  let : IsAffineHom ((GroupScheme.baseChange η[k]).obj P).X.hom := by
    change IsAffineHom (pullback.snd P.X.hom η[k])
    infer_instance
  apply IsUnipotentRadical.of_baseChange (K := K) (hclosed := hi.isClosedSubgroup.baseChange η[k])
  change IsUnipotentRadical
    ((GroupScheme.baseChange (Spec.map φ)).map ((GroupScheme.baseChange η[k]).map i))
  rw [Spec.map_preimage]
  exact hbase

/-- The unchanged radical included in the generic adjoint Borel. -/
abbrev genericRadicalInclusion :
    D.genericRadical ⟶ (GroupScheme.baseChange η[k]).obj D.extension.borel.group :=
  (GroupScheme.baseChange η[k]).map
    (D.extension.retraction.radicalInclusion ≫ D.extension.borel.projection)

theorem isGenericRadical :
    LeviSubgroup.IsGeometricUnipotentRadical D.genericRadicalInclusion := by
  let F := GroupScheme.baseChange η[k]
  let : IsAffineHom D.extension.borel.group.X.hom := D.borelAffine
  let : IsAffineHom (F.obj D.extension.borel.group).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd D.extension.borel.group.X.hom η[k]))
  let := D.isQuotient.isReductive_target.isAffineHom
  have hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range D.genericRadicalInclusion)
      (F.map D.extension.projection) := by
    rw [SubgroupFunctor.range_baseChangeHom]
    exact D.extension.isFppfQuotient.baseChange η[k]
  exact LeviSubgroup.IsGeometricUnipotentRadical.of_torus_quotient
    (D.extension.radical_isClosedSubgroup_of_affine.baseChange η[k]) D.isSourceRadical.smooth
    D.isSourceRadical.connectedSpace D.isSourceRadical.isUnipotent
    (F.map D.extension.projection) hq (D.isTorus.baseChange η[k]).isTorus

private abbrev sourceRadicalInclusion : D.genericRadical ⟶ M.borel :=
  (GroupScheme.baseChange η[k]).map D.extension.retraction.radicalInclusion ≫
    M.integralBorel.genericIso.hom

private theorem isSourceRadicalInclusion : IsUnipotentRadical D.sourceRadicalInclusion :=
  D.isSourceRadical.comp_iso M.integralBorel.genericIso

private theorem sourceRadicalRepresentation :
    (SubgroupFunctor.range M.radicalMap).IsRepresentedBy D.sourceRadicalInclusion := by
  rw [M.isRadical.1.range_eq D.isSourceRadicalInclusion]
  exact D.isSourceRadicalInclusion.isClosedSubgroup.isRepresentedBy_range

/-- Identification of the supplied radical with the radical of the adjoint Borel. -/
def genericRadicalIso : M.radical ≅ D.genericRadical :=
  M.isRadical.1.isClosedSubgroup.isRepresentedBy_range.isoOfIsRepresentedBy
    D.sourceRadicalRepresentation

theorem genericRadicalSquare :
    M.radicalMap ≫ D.genericBorelQuotient =
      D.genericRadicalIso.hom ≫ D.genericRadicalInclusion := by
  have h : D.genericRadicalIso.hom ≫ D.sourceRadicalInclusion = M.radicalMap :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _
  rw [show D.genericRadicalInclusion = D.sourceRadicalInclusion ≫
      D.genericBorelQuotient by
    simp only [genericRadicalInclusion, sourceRadicalInclusion, genericBorelQuotient,
      Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]]
  exact (congrArg (· ≫ D.genericBorelQuotient) h.symm).trans (Category.assoc _ _ _)

section Center

variable {Z : FieldCommGroup k} {z : Z.toGrp ⟶ M.group}

private abbrev genericIntegralKernel :=
  (GroupScheme.baseChange η[k]).obj (GroupScheme.kernel D.quotient)

private abbrev genericIntegralKernelInclusion :
    D.genericIntegralKernel ⟶ (GroupScheme.baseChange η[k]).obj M.model.group :=
  (GroupScheme.baseChange η[k]).map (GroupScheme.kernelι D.quotient)

private theorem isGenericIntegralKernelCenter :
    IsSchemeTheoreticCenter D.genericIntegralKernelInclusion := by
  have h := (D.isQuotient.baseChange η[k]).kernelCenter.iso_comp
    (kernelBaseChangeIso η[k] D.quotient)
  simpa only [kernelBaseChangeIso_hom_ι] using h

private def genericCenterIso (hz : IsSchemeTheoreticCenter z) :
    Z.toGrp ≅ D.genericIntegralKernel :=
  (hz.comp_iso M.model.genericIso.symm).isRepresentedBy.isoOfIsRepresentedBy
    D.isGenericIntegralKernelCenter.isRepresentedBy

/-- The given centre factors through the maximal torus via the integral kernel. -/
def centerToTorus (hz : IsSchemeTheoreticCenter z) : Z.toGrp ⟶ M.torus.toGrp :=
  (D.genericCenterIso hz).hom ≫ (GroupScheme.baseChange η[k]).map D.extension.centerToTorus ≫
    M.torusModel.genericIso.hom

theorem centerToTorus_comp (hz : IsSchemeTheoreticCenter z) :
    D.centerToTorus hz ≫ M.torusToBorel ≫ M.borelMap = z := by
  let F := GroupScheme.baseChange η[k]
  have h : (D.genericCenterIso hz).hom ≫ F.map (GroupScheme.kernelι D.quotient) =
      z ≫ M.model.genericIso.inv :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _
  change ((D.genericCenterIso hz).hom ≫ F.map D.extension.centerToTorus ≫
      M.torusModel.genericIso.hom) ≫ M.torusToBorel ≫ M.borelMap = z
  rw [Category.assoc, Category.assoc, ← M.torusModelHom.generic_comm]
  change (D.genericCenterIso hz).hom ≫ F.map D.extension.centerToTorus ≫
    F.map (M.integralTorusToBorel ≫ M.integralBorelMap.hom) ≫ M.model.genericIso.hom = z
  rw [← Category.assoc (F.map D.extension.centerToTorus), ← F.map_comp,
    D.extension.centerToTorus_comp, ← Category.assoc, h,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem centerToTorus_closed (hz : IsSchemeTheoreticCenter z) :
    IsClosedSubgroup (D.centerToTorus hz) := by
  apply IsClosedSubgroup.of_comp M.isBorelPair.2.2.1
  rw [D.centerToTorus_comp hz]
  exact hz.1

theorem genericTorusQuotient_fppf (hz : IsSchemeTheoreticCenter z) :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (D.centerToTorus hz))
      D.genericTorusQuotient := by
  let F := GroupScheme.baseChange η[k]
  have h : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range
      (F.map D.extension.centerToTorus)) (F.map D.extension.torus.projection) := by
    rw [SubgroupFunctor.range_baseChangeHom]
    exact D.extension.torus_quotient.baseChange η[k]
  have h' := h.comapIso M.torusModel.genericIso
  rw [← SubgroupFunctor.range_comp_iso (F.map D.extension.centerToTorus)
    M.torusModel.genericIso] at h'
  change RelativeRoot.IsFppfQuotient
    (SubgroupFunctor.range ((D.genericCenterIso hz).hom ≫
      F.map D.extension.centerToTorus ≫ M.torusModel.genericIso.hom))
    D.genericTorusQuotient
  rw [SubgroupFunctor.range_iso_precomp]
  exact h'

end Center

end IntegralAdjointPair
end Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel
