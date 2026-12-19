import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModel
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelReduction
import Langlands.GroupScheme.IntegralModel.TorusModelFibrewiseMaximal
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.Reductive.RelativeCentralQuotientProof
import Langlands.GroupScheme.Derived.RelativeMaximalTorusIntersection
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.GroupScheme.CommutativeSubgroupIntersection
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # Reductive models of the simply connected derived cover and of a maximal torus in it -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- Existence of a simply connected central cover over the valuation ring of a nonarchimedean
local field, for a reductive group scheme with semisimple geometric fibres whose generic fibre
has a simply connected central cover. -/
def LocalSimplyConnectedCentralCover : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))), IsReductive G →
    (∀ s : Spec (CommRingCat.of ↥𝒪[F]), IsSemisimple (geometricFiber G s)) →
    ∀ {Sc : GroupScheme (Spec (CommRingCat.of F))}
      (π : Sc ⟶ (baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj G),
      IsSimplyConnected Sc → IsCentralIsogeny π →
      ∃ (C : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (p : C ⟶ G),
        IsReductive C ∧ IsFibrewiseSimplyConnected C ∧ IsCentralIsogeny p

/-- **Reductive models of the simply connected cover**, from simply connected central covers
over the valuation ring. -/
theorem simplyConnectedCoverModel_of_localSimplyConnectedCentralCover
    (h : LocalSimplyConnectedCentralCover.{u}) :
    SimplyConnectedCoverModelStatement.{u} := by
  intro F _ _ _ _ D 𝒟 h𝒟 T t ht 𝒯 h𝒯 ⟨φT⟩ Der Sc d π hc
  -- The relative derived group of the model.
  obtain ⟨𝒟', j, ⟨hj, hnormal, h𝒟', h𝒟'ss, Q, q, hQ, hq⟩, -⟩ :=
    relativeDerivedGroup _ 𝒟.group h𝒟
  -- the generic fibre of the derived group is the derived group of `D`
  have hjη : IsDerivedSubgroup
      ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map j ≫ 𝒟.genericIso.hom) :=
    (isDerivedSubgroup_fieldFiber_of_semisimple_torusQuotient j hj h𝒟' h𝒟'ss q hQ hq
      (Spec.algebraMap (↥𝒪[F]) F)).comp_iso_via_comap 𝒟.genericIso
  let eD : Der ≅ (baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj 𝒟' :=
    hc.isDerivedSubgroup.iso hjη
  -- Its simply connected central cover.
  obtain ⟨𝒞, p, h𝒞, h𝒞sc, hp⟩ := h 𝒟' h𝒟' h𝒟'ss (π ≫ eD.hom)
    hc.isSimplyConnectedCover.isSimplyConnected
    (hc.isSimplyConnectedCover.isCentralIsogeny.comp_iso eD)
  -- the generic fibre of the relative cover is a simply connected cover of `Der`
  have hsc : IsSimplyConnected ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj 𝒞) :=
    (fieldSimplyConnected_iff_geometricFiber 𝒞 (Spec.algebraMap (↥𝒪[F]) F)).2 (h𝒞sc _)
  have hDss : IsSemisimple Der := hc.isSimplyConnectedCover.isSemisimple
  have hqη : IsCentralIsogeny ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫ eD.inv) :=
    (hp.baseChange (Spec.algebraMap (↥𝒪[F]) F)).comp_iso eD.symm
  have hcov : IsSimplyConnectedCover
      ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫ eD.inv) :=
    ⟨hDss, hsc, hqη, simplyConnectedCentralCoverUniversalProperty F _ Der _ hsc hDss hqη⟩
  let eC : Sc ≅ (baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj 𝒞 :=
    hc.isSimplyConnectedCover.iso hcov
  have : IsAffineHom 𝒞.X.hom := h𝒞.isAffineHom
  have : Smooth 𝒞.X.hom := h𝒞.smooth
  let N : LocalFieldIntegralModel F Sc := { group := 𝒞, genericIso := eC.symm }
  have hcomm : (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map (p ≫ j) ≫ 𝒟.genericIso.hom =
      N.genericIso.hom ≫ π ≫ d := by
    change _ = eC.inv ≫ π ≫ d
    calc (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map (p ≫ j) ≫ 𝒟.genericIso.hom
        = (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫
            ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map j ≫ 𝒟.genericIso.hom) := by
          rw [Functor.map_comp, Category.assoc]
      _ = (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫ eD.inv ≫ d := by
          rw [hc.isDerivedSubgroup.iso_inv_comp hjη]
      _ = eC.inv ≫ (eC.hom ≫ (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫ eD.inv) ≫ d := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = eC.inv ≫ π ≫ d := by
          rw [hc.isSimplyConnectedCover.iso_hom_comp hcov]
  let φ : N.Hom 𝒟 (π ≫ d) := ⟨p ≫ j, hcomm⟩
  have : IsClosedImmersion j.hom.hom.left := hj
  have : IsFinite p.hom.hom.left := hp.isFinite
  have : UniversallyClosed φ.hom.hom.hom.left := by
    change UniversallyClosed (p.hom.hom.left ≫ j.hom.hom.left)
    infer_instance
  refine ⟨N, h𝒞, ⟨φ⟩, φ.comap_integralPoints_of_universallyClosed, ?_⟩
  -- The torus model is a closed fibrewise maximal torus of the reductive model.
  have : IsCommMonObj 𝒯.group.X := IntegralModel.isCommMonObj_group 𝒯
  let 𝒯c : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])) := { toGrp := 𝒯.group }
  obtain ⟨hclT, hfmT⟩ := IntegralModel.Hom.isClosedSubgroup_isFibrewiseMaximalTorus h𝒟 ht h𝒯 φT
  have h𝒯T : RelativeTorus.IsTorus 𝒯.group := relativeTorus_of_commutative_reductive 𝒯c h𝒯
  -- Its intersection with the relative derived group is a maximal torus of the latter.
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  let 𝒜 := commutativeSubgroupIntersection (T := 𝒯c) φT.hom j
  let iA : 𝒜.toGrp ⟶ 𝒟' := commutativeSubgroupIntersectionSnd (T := 𝒯c) φT.hom j
  let a : 𝒜.toGrp ⟶ 𝒯.group := commutativeSubgroupIntersectionFst (T := 𝒯c) φT.hom j
  have ha : a ≫ φT.hom = iA ≫ j := commutativeSubgroupIntersection_condition (T := 𝒯c) φT.hom j
  have h𝒜 : RelativeTorus.IsTorus 𝒜.toGrp :=
    relativeTorus_relativeDerivedIntersection (T := 𝒯c) h𝒟 j hj h𝒟' h𝒟'ss q hQ hq φT.hom hclT
      hfmT h𝒯T hnormal
  have hiAcl : IsClosedSubgroup iA :=
    isClosedSubgroup_commutativeSubgroupIntersectionSnd (T := 𝒯c) φT.hom j hclT
  have hiAmax : IsFibrewiseMaximalTorus iA :=
    isFibrewiseMaximalTorus_relativeDerivedIntersection (T := 𝒯c) h𝒟 j hj h𝒟' h𝒟'ss q hQ hq
      φT.hom hfmT
  -- Its preimage in the cover is a maximal torus of the cover.
  have hpq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι p)) p :=
    ⟨hp.flat, hp.surjective, hp.locallyOfFinitePresentation, rfl⟩
  have : IsAffineHom 𝒟'.X.hom := h𝒟'.isAffineHom
  obtain ⟨T'', i', ⟨hT'', hi'cl, hi'max⟩, hrange⟩ :=
    (relativeCentralQuotient _ 𝒞 h𝒞 (kernel p) (kernelι p) (kernelι_isClosedImmersion p)
      hp.isCentral_kernelι hp.kernel_flat 𝒟' p hpq).2.2.2.1 𝒜 iA ⟨h𝒜, hiAcl, hiAmax⟩
  have : Mono iA.hom.hom := by
    have : IsClosedImmersion iA.hom.hom.left := hiAcl
    exact Over.mono_of_mono_left _
  have hr : (SubgroupFunctor.range iA).IsRepresentedBy iA := ⟨inferInstance, rfl⟩
  have hle : SubgroupFunctor.range (i' ≫ p) ≤ SubgroupFunctor.range iA := by
    rintro U x ⟨y, rfl⟩
    have hy : y ≫ i'.hom.hom ∈ (SubgroupFunctor.range i').carrier U := ⟨y, rfl⟩
    rw [← hrange] at hy
    change (y ≫ i'.hom.hom) ≫ p.hom.hom ∈ (SubgroupFunctor.range iA).carrier U at hy
    change y ≫ (i' ≫ p).hom.hom ∈ (SubgroupFunctor.range iA).carrier U
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact hy
  let g' : T''.toGrp ⟶ 𝒜.toGrp := hr.factorHom (i' ≫ p) hle
  have hg' : g' ≫ iA = i' ≫ p := hr.factorHom_comp (i' ≫ p) hle
  -- Generic fibres.
  have : IsAffineHom T''.X.hom := hT''.isAffineHom
  have : Smooth T''.X.hom := hT''.smooth
  let T' := (CommGroupScheme.baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj T''
  let 𝒯' : LocalFieldIntegralModel F T'.toGrp := { group := T''.toGrp, genericIso := Iso.refl _ }
  let t' : T'.toGrp ⟶ Sc := N.genericTorusMap T'' i'
  let g : T'.toGrp ⟶ T.toGrp :=
    (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map (g' ≫ a) ≫ 𝒯.genericIso.hom
  have ht' : IsMaximalTorus t' := N.isMaximalTorus_genericTorusMap T'' i' hi'max
  have hsq : i' ≫ p ≫ j = (g' ≫ a) ≫ φT.hom := by
    rw [Category.assoc, ha, ← Category.assoc g', hg', Category.assoc]
  have htg : t' ≫ π ≫ d = g ≫ t := by
    have h1 : t' ≫ π ≫ d = (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map i' ≫
        (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map (p ≫ j) ≫ 𝒟.genericIso.hom := by
      rw [hcomm]
      simp only [t', IntegralModel.genericTorusMap, Category.assoc]
    rw [h1, ← Category.assoc, ← Functor.map_comp, hsq, Functor.map_comp, Category.assoc,
      φT.generic_comm]
    simp only [g, Category.assoc]
  refine ⟨T', t', g, ht', htg, 𝒯', hT''.isReductive, ⟨⟨i', ?_⟩⟩⟩
  change _ = 𝟙 _ ≫ t'
  simp only [Category.id_comp, t', IntegralModel.genericTorusMap]

/-- **Reductive models of the simply connected cover**, from the existence of simply connected
central covers of semisimple group schemes over an affine base. -/
theorem simplyConnectedCoverModel_of_affineSimplyConnectedCentralCover
    (h : AffineSimplyConnectedCentralCoverStatement.{u}) :
    SimplyConnectedCoverModelStatement.{u} :=
  simplyConnectedCoverModel_of_localSimplyConnectedCentralCover
    fun G hG hss _ _ _ _ => h _ G hG hss

end Langlands.GroupScheme
