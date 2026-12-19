import Langlands.GroupScheme.IntegralModel.TorusCentralizerModel
import Langlands.GroupScheme.IntegralModel.TorusCocharacterStatement
import Langlands.GroupScheme.IntegralModel.DynamicCentralizer
import Langlands.GroupScheme.IntegralModel.LocalReductivity
import Langlands.GroupScheme.IntegralModel.GenericCommutativity
import Langlands.GroupScheme.Torus.CommutativeReductive
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Absolute.SplitTorusDynamicDescent
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReduction
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.SubgroupBaseChange

/-! # Reductive models of centralizers of split tori: reduction to cocharacters of torus models -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- A homomorphism from a commutative group scheme whose image is centralized by a maximal
torus of a connected reductive group factors through that torus. Here the image of `a ≫ r` is
centralized by `t = tR ≫ r` because `r` represents the centralizer of `a ≫ r`. -/
theorem exists_factor_maximalTorus_of_isRepresentedBy_torusCentralizer
    {k : Type u} [Field k] {D R : GroupScheme (Spec (CommRingCat.of k))}
    (hD : IsConnectedReductive D)
    {T A : CommGroupScheme (Spec (CommRingCat.of k))} (t : T.toGrp ⟶ D) (ht : IsMaximalTorus t)
    (r : R ⟶ D) (tR : T.toGrp ⟶ R) (htR : tR ≫ r = t) (a : A.toGrp ⟶ R)
    (hr : (torusCentralizer (a ≫ r)).IsRepresentedBy r) :
    ∃ f : A.toGrp ⟶ T.toGrp, f ≫ t = a ≫ r := by
  have hle : SubgroupFunctor.range (a ≫ r) ≤ torusCentralizer t := by
    intro U g hg
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hg
    intro V b y
    have hy : y ≫ t.hom.hom ∈ (torusCentralizer (a ≫ r)).carrier V := by
      rw [← hr.2]
      refine SubgroupFunctor.mem_range.mpr ⟨y ≫ tR.hom.hom, ?_⟩
      rw [← htR, Grp.comp_hom_hom, Category.assoc]
    have hc := hy V (𝟙 V) (b ≫ x)
    rw [Category.id_comp, Category.assoc] at hc
    exact hc.symm
  rw [maximalTorusCentralizer k D hD T t ht] at hle
  have : IsClosedImmersion t.hom.hom.left := ht.2.1
  have hrep : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨Over.mono_of_mono_left _, rfl⟩
  exact ⟨hrep.factorHom (a ≫ r) hle, hrep.factorHom_comp _ _⟩

namespace IntegralModel

/-- **Reduction.** The extension of cocharacters of torus models over the integers of a local
field implies the existence of reductive models of centralizers of split tori containing a
maximal torus with a reductive model. -/
theorem torusCentralizerModel_of_torusModelCocharacter
    (hcochar : TorusModelCocharacterStatement.{u}) : TorusCentralizerModelStatement.{u} := by
  intro F _ _ _ _ D R 𝒟 h𝒟 T t ht 𝒯 h𝒯 h𝒯𝒟 r tR htR A hA a hr
  obtain ⟨φ⟩ := h𝒯𝒟
  -- The two fibres of the ambient model are connected reductive.
  have hD : IsConnectedReductive D :=
    (h𝒟.isConnectedReductive_algebraMap F).of_iso 𝒟.genericIso.symm
  have hDs : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj 𝒟.group) :=
    h𝒟.isConnectedReductive_algebraMap 𝓀[F]
  have : Smooth D.X.hom := hD.smooth
  have : IsAffineHom D.X.hom := hD.isAffineHom
  have : ConnectedSpace D.X.left := hD.connectedSpace
  have : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  have : Smooth 𝒟.group.X.hom := h𝒟.smooth
  have : IsAffine 𝒟.group.X.left := isAffine_of_isAffineHom 𝒟.group.X.hom
  -- A cocharacter of `A` with the same centralizer as `A`.
  obtain ⟨ν, hν⟩ := hA.exists_cocharacter_centralizer_eq (a ≫ r)
  -- `A` lies in the maximal torus `T`.
  obtain ⟨f, hf⟩ :=
    exists_factor_maximalTorus_of_isRepresentedBy_torusCentralizer hD t ht r tR htR a hr
  -- The torus model is a relative torus.
  have : IsCommMonObj 𝒯.group.X := isCommMonObj_group 𝒯
  let 𝒯c : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])) := { toGrp := 𝒯.group }
  have h𝒯T : RelativeTorus.IsTorus 𝒯.group := relativeTorus_of_commutative_reductive 𝒯c h𝒯
  -- Extend the cocharacter over the integers, and push it into the ambient model.
  obtain ⟨χ, hχ⟩ := hcochar F T.toGrp 𝒯 h𝒯T (CommGroupScheme.groupHom ν ≫ f)
  let χD := χ ≫ φ.hom
  have hχD : Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χD ≫ 𝒟.genericIso.hom =
      CommGroupScheme.groupHom ν ≫ a ≫ r := by
    rw [Dynamic.baseChangeCocharacter_comp, Category.assoc, φ.generic_comm, ← Category.assoc,
      hχ, Category.assoc, hf]
  -- `r` represents the dynamic centralizer of the generic cocharacter.
  have hrν : (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ a ≫ r)).IsRepresentedBy r := by
    rw [hν]
    exact hr
  have hrclosed : IsClosedSubgroup r :=
    Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ hrν
  have hpres : SubgroupFunctor.range (r ≫ 𝒟.genericIso.inv) =
      Dynamic.centralizer (Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χD) := by
    have h := hrν
    rw [← hχD] at h
    exact (h.comp_iso 𝒟.genericIso.symm).2.trans
      (Dynamic.centralizer_eq_comap_of_iso _ 𝒟.genericIso).symm
  -- The model: the integral dynamic centralizer of `χD`.
  let ℛ := DynamicCentralizer.model 𝒟 χD r hrclosed hpres
  let incl := DynamicCentralizer.inclusion 𝒟 χD r hrclosed hpres
  have hR : IsConnectedReductive R :=
    dynamicCentralizerReductive F D hD _ R r hrclosed hrν
  have hRs : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj ℛ.group) :=
    dynamicCentralizerReductive 𝓀[F] _ hDs
      (Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] 𝓀[F]) χD) _ _
      ((Dynamic.Affine.isClosedSubgroup_centralizerHom χD).baseChange _)
      (Dynamic.isRepresentedBy_centralizer_baseChange _ χD
        (Dynamic.Affine.isRepresentedBy_centralizerHom χD))
  refine ⟨ℛ, ℛ.isReductive_of_reductive_localField hR hRs, ⟨incl⟩, ?_⟩
  ext ℓ
  rw [Subgroup.mem_comap]
  constructor
  · intro h
    exact incl.mem_integralPoints_of_map_mem
      (DynamicCentralizer.isClosedSubgroup_inclusion 𝒟 χD r hrclosed hpres) h
  · intro h
    exact incl.map_mem_integralPoints h

end IntegralModel

end Langlands.GroupScheme
