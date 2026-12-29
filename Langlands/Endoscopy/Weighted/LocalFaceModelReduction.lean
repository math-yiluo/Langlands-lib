import Langlands.Endoscopy.Weighted.LocalFaceModelGeneric
import Langlands.Endoscopy.Weighted.LocalFaceModelExistence
import Langlands.Endoscopy.Weighted.LocalParabolicFactor
import Langlands.GroupScheme.IntegralModel.DynamicCentralizer
import Langlands.GroupScheme.IntegralModel.ReductiveModelTorusIsoStatement
import Langlands.GroupScheme.IntegralModel.SmoothIntersection
import Langlands.GroupScheme.IntegralModel.Iso
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupScheme.Dynamic.RelativeCentralizerComparison
import Langlands.GroupScheme.Dynamic.CentralizerFromResidueFibres
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # Integral face embeddings from the integral isomorphism theorem -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe u v a b c
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

/-- The integral isomorphism theorem for smooth reductive models with prescribed tori gives
the integral face embeddings. -/
theorem localFaceModel_of_reductiveModelTorusIso
    (hA : IntegralModel.ReductiveModelTorusIsoStatement.{u})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    (π : UnramifiedQuotient F Γ) (p : ℕ) [Fact p.Prime] [CharP F p] :
    LocalFaceModelStatement.{u, v, a, b, c} π p := by
  intro D D' ρ ρ' S S' C C' h h' ν d r hroot hcoroot hgal
  classical
  have hg {A B E : CommGroupScheme (Spec (CommRingCat.of F))} (x : A ⟶ B) (y : B ⟶ E) :
      CommGroupScheme.groupHom x ≫ CommGroupScheme.groupHom y =
        CommGroupScheme.groupHom (x ≫ y) := rfl
  obtain ⟨j, iso, hrep, hcomp, hweight⟩ :=
    LocalLevi.exists_genericFace C C' h ν d r hroot hcoroot hgal
  -- an integral cocharacter through the integral torus of `C`
  obtain ⟨T, jT, hT, hjT, hmaxT, t, ht⟩ := h.torus
  obtain ⟨T', jT', hT', hjT', hmaxT', t', ht'⟩ := h'.torus
  let : Smooth T.toGrp.X.hom := hT.smooth
  let N : IntegralModel ↥𝒪[F] F C.P.torus.toGrp :=
    { group := T.toGrp
      affine := hT.isAffineHom
      genericIso :=
        { hom := CommGroupScheme.groupHom t.hom
          inv := CommGroupScheme.groupHom t.inv
          hom_inv_id := congrArg Additive.toMul t.hom_inv_id
          inv_hom_id := congrArg Additive.toMul t.inv_hom_id } }
  obtain ⟨τ₀, hτ₀⟩ := IntegralModel.torusModelCocharacter F C.P.torus.toGrp N hT
    (CommGroupScheme.groupHom ν)
  let χ := τ₀ ≫ jT
  have hχ : C.B.genericCocharacter χ = C.torusMap ν := by
    rw [IntegralModel.genericCocharacter, Dynamic.baseChangeCocharacter_comp, Category.assoc,
      ht, ← Category.assoc, hτ₀, LocalLevi.torusMap]
  -- the generic face embedding is a closed subgroup presenting the integral centralizer
  have hm := C.B.isRepresentedBy_cellLeviHom χ
  rw [hχ] at hm
  have hj : IsClosedSubgroup j := by
    rw [← hrep.isoOfIsRepresentedBy_hom_comp hm]
    exact IsClosedSubgroup.iso_comp (hrep.isoOfIsRepresentedBy hm) (C.B.cellLeviHom_closed _)
  have hrep' : (Dynamic.centralizer (C.B.genericCocharacter χ)).IsRepresentedBy j := by
    rw [hχ]
    exact hrep
  have hrange : SubgroupFunctor.range (j ≫ C.B.genericIso.inv) =
      Dynamic.centralizer (Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ) :=
    (hrep'.comp_iso C.B.genericIso.symm).2.trans
      (Dynamic.centralizer_eq_comap_of_iso _ C.B.genericIso).symm
  have : Smooth C.B.group.X.hom := C.smooth
  let Z := IntegralModel.DynamicCentralizer.model C.B χ j hj hrange
  let incl := IntegralModel.DynamicCentralizer.inclusion C.B χ j hj hrange
  have hincl : IsClosedSubgroup incl.hom :=
    IntegralModel.DynamicCentralizer.isClosedSubgroup_inclusion C.B χ j hj hrange
  have hZ : Z.genericIso.hom ≫ j =
      (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map (Dynamic.Affine.centralizerHom χ) ≫
        C.B.genericIso.hom :=
    IntegralModel.DynamicCentralizer.genericIso_hom_comp C.B χ j hj hrange
  -- the integral torus of `C` lies in the integral centralizer
  have hcz := Dynamic.Affine.isRepresentedBy_centralizerHom χ
  let jS := Dynamic.torusFactor jT τ₀ hcz
  have hjS : jS ≫ Dynamic.Affine.centralizerHom χ = jT := Dynamic.torusFactor_comp jT τ₀ hcz
  have hcl := Dynamic.Affine.isClosedSubgroup_centralizerHom χ
  have hjSc : IsClosedSubgroup jS := IsClosedSubgroup.of_comp hcl (by rw [hjS]; exact hjT)
  have hmaxS : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj T)
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map jS) :=
    IsMaximalTorus.of_comp (hcl.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F]))
      (by rw [← CategoryTheory.Functor.map_comp, hjS]; exact hmaxT)
  have hZs : Z.IsSmooth := Dynamic.smooth_affineCentralizer_overRing χ C.smooth
  have hZk : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj Z.group) :=
    dynamicCentralizerReductive 𝓀[F] _ C.special
      (Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] 𝓀[F]) χ) _
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map (Dynamic.Affine.centralizerHom χ))
      (hcl.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F]))
      (Dynamic.isRepresentedBy_centralizer_baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F]) χ hcz)
  -- the generic torus coordinates
  let τ := t' ≪≫ iso.symm ≪≫ t.symm
  have hcomp' : C'.P.inclusion ≫ C'.i ≫ j =
      CommGroupScheme.groupHom iso.inv ≫ C.P.inclusion ≫ C.i := by
    rw [← hcomp, ← Category.assoc (CommGroupScheme.groupHom iso.inv), hg, iso.inv_hom_id]
    exact (Category.id_comp _).symm
  have hτt : τ.hom ≫ t.hom = t'.hom ≫ iso.inv := by simp [τ]
  have hf : C'.B.genericTorusMap T' jT' ≫ (Iso.refl C'.G).hom =
      CommGroupScheme.groupHom τ.hom ≫ Z.genericTorusMap T jS := by
    apply hrep.hom_ext
    have hT2 : (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map jS ≫
        (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map (Dynamic.Affine.centralizerHom χ) =
        (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map jT := by
      rw [← CategoryTheory.Functor.map_comp, hjS]
    simp only [IntegralModel.genericTorusMap, Iso.refl_hom, Category.comp_id, Category.assoc]
    rw [reassoc_of% ht', hcomp', hZ, reassoc_of% hT2, ht, reassoc_of% hg, reassoc_of% hg, hτt]
  obtain ⟨f', ⟨Φ⟩, hf'⟩ := hA F C'.G C'.G C'.redG C'.redG C'.B Z C'.smooth hZs C'.special hZk
    T' T jT' jS hT' hT hjT' hjSc hmaxT' hmaxS τ (Iso.refl _) hf
  -- `f'` fixes the torus of `C'`
  have hfix : C'.P.inclusion ≫ C'.i ≫ f'.hom = C'.P.inclusion ≫ C'.i := by
    have h1 : C'.B.genericTorusMap T' jT' ≫ f'.hom = C'.B.genericTorusMap T' jT' := by
      rw [hf', ← hf, Iso.refl_hom, Category.comp_id]
    simp only [IntegralModel.genericTorusMap, Category.assoc] at h1
    rw [reassoc_of% ht', ht'] at h1
    have e1 : CommGroupScheme.groupHom t'.inv ≫ CommGroupScheme.groupHom t'.hom = 𝟙 _ := by
      rw [hg, t'.inv_hom_id]
      rfl
    calc C'.P.inclusion ≫ C'.i ≫ f'.hom
        = (CommGroupScheme.groupHom t'.inv ≫ CommGroupScheme.groupHom t'.hom) ≫
            C'.P.inclusion ≫ C'.i ≫ f'.hom := by rw [e1, Category.id_comp]
      _ = (CommGroupScheme.groupHom t'.inv ≫ CommGroupScheme.groupHom t'.hom) ≫
            C'.P.inclusion ≫ C'.i := by rw [Category.assoc, h1, Category.assoc]
      _ = C'.P.inclusion ≫ C'.i := by rw [e1, Category.id_comp]
  exact ⟨{ j := f'.hom ≫ j
           rep := hrep.precomp_iso f'
           model := Φ.toHom.comp incl
           closed := IsClosedSubgroup.iso_comp Φ.iso hincl
           iso := iso
           comp := by rw [reassoc_of% hfix]; exact hcomp
           weight := hweight }⟩

end Langlands.Endoscopy.Weighted
