import Langlands.GroupScheme.IntegralModel.TorusCentralizerModelReduction
import Langlands.GroupScheme.IntegralModel.TorusCentralizerTorusModel
import Langlands.GroupScheme.IntegralModel.TorusCocharacterProof

/-! # Reductive models of centralizers of split tori containing the torus model: proof

The model of `R = Z_D(A)` is the integral dynamic centralizer `Z_𝒟(λ)` of a cocharacter `λ` of
the torus model `𝒯`, as in `torusCentralizerModel_of_torusModelCocharacter`. Since `λ` factors
through the commutative group `𝒯`, the morphism `𝒯 ⟶ 𝒟` factors through `Z_𝒟(λ)`. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Opposite
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace Dynamic

/-- A homomorphism from a commutative group scheme has its image in the dynamic centralizer of
every cocharacter that factors through it. -/
theorem range_le_centralizer_comp {S : Scheme.{u}} {G : GroupScheme S} {C : CommGroupScheme S}
    (i : C.toGrp ⟶ G) (b : (Gm S).toGrp ⟶ C.toGrp) :
    SubgroupFunctor.range i ≤ centralizer (b ≫ i) := by
  intro T g hg
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hg
  have hc := (Commute.all (snd T (Gm S).X ≫ b.hom.hom) (fst T (Gm S).X ≫ t)).map
      (((yonedaGrp.map i).app (op (T ⊗ (Gm S).X))).hom)
  change Commute ((snd T (Gm S).X ≫ b.hom.hom) ≫ i.hom.hom)
    ((fst T (Gm S).X ≫ t) ≫ i.hom.hom) at hc
  rw [mem_centralizer, orbit]
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  rw [hc.eq, mul_inv_cancel_right]

end Dynamic

namespace IntegralModel

/-- **Reduction.** The extension of cocharacters of torus models over the integers of a local
field implies the existence of reductive models of centralizers of split tori containing a
maximal torus with a reductive model, to which the torus model maps. -/
theorem torusCentralizerTorusModel_of_torusModelCocharacter
    (hcochar : TorusModelCocharacterStatement.{u}) :
    TorusCentralizerTorusModelStatement.{u} := by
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
  -- The torus model lands in the dynamic centralizer, since `χD` factors through it.
  obtain ⟨ψ, hψ⟩ := (Dynamic.Affine.isRepresentedBy_centralizerHom χD).exists_comp_eq φ.hom
    (Dynamic.range_le_centralizer_comp (C := 𝒯c) φ.hom χ)
  refine ⟨ℛ, ℛ.isReductive_of_reductive_localField hR hRs, ⟨incl⟩, ?_, ⟨⟨ψ, ?_⟩⟩⟩
  · ext ℓ
    rw [Subgroup.mem_comap]
    constructor
    · intro h
      exact incl.mem_integralPoints_of_map_mem
        (DynamicCentralizer.isClosedSubgroup_inclusion 𝒟 χD r hrclosed hpres) h
    · intro h
      exact incl.map_mem_integralPoints h
  · -- Generic compatibility, checked after composing with the monomorphism `r`.
    apply hrν.hom_ext
    change _ ≫ (DynamicCentralizer.genericIso 𝒟 χD r hrclosed hpres).hom ≫ r = _
    rw [Category.assoc, DynamicCentralizer.genericIso_hom_comp, htR]
    have h1 := congrArg (fun g => g ≫ 𝒟.genericIso.hom)
      (congrArg (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map hψ)
    simp only [Functor.map_comp, Category.assoc] at h1
    exact h1.trans φ.generic_comm

/-- **Reductive models of centralizers of split tori, containing the torus model.** Over a
nonarchimedean local field, the centralizer `R = Z_D(A)` of a split torus `A` that contains a
maximal torus `T` of `D` with a reductive model `𝒯 ⟶ 𝒟` has a reductive model `ℛ ⟶ 𝒟`
extending `R ⟶ D`, with integral points `𝒟(𝒪) ∩ R(F)`, to which `𝒯` maps. -/
theorem torusCentralizerTorusModel : TorusCentralizerTorusModelStatement.{u} :=
  torusCentralizerTorusModel_of_torusModelCocharacter torusModelCocharacter

end IntegralModel

end Langlands.GroupScheme
