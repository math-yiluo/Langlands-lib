import Langlands.Endoscopy.Weighted.GeometricFixedCoset
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverTorusModelReduction
import Langlands.GroupScheme.IntegralModel.GenericPointGroup

/-! # The preimage in a central cover of the derived integral group of a torus model -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **The preimage torus in the cover.** Let `j : 𝒟' ⟶ M` be the integral derived subgroup of a
reductive model `M` of `H`, with its torus quotient, and `p : L ⟶ 𝒟'` a central isogeny from the
group of a reductive model `L` of `C`, such that `p ≫ j` is a model homomorphism `φ` extending
`f : C ⟶ H`. For a maximal torus `t : T ⟶ H` with a reductive model mapping to `M`, there is a
closed fibrewise maximal relative torus `i' : T'' ⟶ L` whose geometric points are exactly the
points of `C` whose image under `f` lies in the image of `T`. -/
theorem exists_coverTorus {H C : GroupScheme (Spec (CommRingCat.of F))} {f : C ⟶ H}
    (M : IntegralModel ↥𝒪[F] F H) (hM : IsReductive M.group)
    (L : IntegralModel ↥𝒪[F] F C) (hL : IsReductive L.group)
    {𝒟' : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))} (j : 𝒟' ⟶ M.group) (p : L.group ⟶ 𝒟')
    (hj : IsClosedSubgroup j) (hnormal : (SubgroupFunctor.range j).IsNormal)
    (h𝒟' : IsReductive 𝒟') (h𝒟'ss : ∀ s, IsSemisimple (geometricFiber 𝒟' s))
    {Q : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))} (q : M.group ⟶ Q)
    (hQ : RelativeTorus.IsTorus Q) (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) q)
    (hp : IsCentralIsogeny p) (φ : L.Hom M f) (hφ : φ.hom = p ≫ j)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ H) (ht : IsMaximalTorus t)
    (𝒯 : IntegralModel ↥𝒪[F] F T.toGrp) (h𝒯 : IsReductive 𝒯.group) (φT : 𝒯.Hom M t) :
    ∃ (T'' : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (i' : T''.toGrp ⟶ L.group),
      RelativeTorus.IsTorus T''.toGrp ∧ IsClosedSubgroup i' ∧ IsFibrewiseMaximalTorus i' ∧
      ∀ c : C.affinePoints (CommAlgCat.of F (SeparableClosure F)),
        C.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F)) c ∈
            (affinePointsTarget T.toGrp t (CommAlgCat.of F (SeparableClosure F))).range ↔
          ∃ y : Lie.AffinePoints T''.toGrp (SeparableClosure F),
            L.genericPointMulEquiv (SeparableClosure F) c = y ≫ i'.hom.hom := by
  have : IsAffineHom L.group.X.hom := hL.isAffineHom
  have : Smooth L.group.X.hom := hL.smooth
  -- The torus model is a closed fibrewise maximal torus of the reductive model.
  have : IsCommMonObj 𝒯.group.X := IntegralModel.isCommMonObj_group 𝒯
  let 𝒯c : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])) := { toGrp := 𝒯.group }
  obtain ⟨hclT, hfmT⟩ := IntegralModel.Hom.isClosedSubgroup_isFibrewiseMaximalTorus hM ht h𝒯 φT
  have h𝒯T : RelativeTorus.IsTorus 𝒯.group := relativeTorus_of_commutative_reductive 𝒯c h𝒯
  -- Its intersection with the relative derived group is a maximal torus of the latter.
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  let 𝒜 := commutativeSubgroupIntersection (T := 𝒯c) φT.hom j
  let iA : 𝒜.toGrp ⟶ 𝒟' := commutativeSubgroupIntersectionSnd (T := 𝒯c) φT.hom j
  let a : 𝒜.toGrp ⟶ 𝒯.group := commutativeSubgroupIntersectionFst (T := 𝒯c) φT.hom j
  have ha : a ≫ φT.hom = iA ≫ j := commutativeSubgroupIntersection_condition (T := 𝒯c) φT.hom j
  have h𝒜 : RelativeTorus.IsTorus 𝒜.toGrp :=
    relativeTorus_relativeDerivedIntersection (T := 𝒯c) hM j hj h𝒟' h𝒟'ss q hQ hq φT.hom hclT
      hfmT h𝒯T hnormal
  have hiAcl : IsClosedSubgroup iA :=
    isClosedSubgroup_commutativeSubgroupIntersectionSnd (T := 𝒯c) φT.hom j hclT
  have hiAmax : IsFibrewiseMaximalTorus iA :=
    isFibrewiseMaximalTorus_relativeDerivedIntersection (T := 𝒯c) hM j hj h𝒟' h𝒟'ss q hQ hq
      φT.hom hfmT
  -- Its preimage in the cover is a maximal torus of the cover.
  have hpq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι p)) p :=
    ⟨hp.flat, hp.surjective, hp.locallyOfFinitePresentation, rfl⟩
  have : IsAffineHom 𝒟'.X.hom := h𝒟'.isAffineHom
  obtain ⟨T'', i', ⟨hT'', hi'cl, hi'max⟩, hrange⟩ :=
    (relativeCentralQuotient _ L.group hL (GroupScheme.kernel p) (kernelι p) (kernelι_isClosedImmersion p)
      hp.isCentral_kernelι hp.kernel_flat 𝒟' p hpq).2.2.2.1 𝒜 iA ⟨h𝒜, hiAcl, hiAmax⟩
  refine ⟨T'', i', hT'', hi'cl, hi'max, fun c => ?_⟩
  -- Membership in the preimage torus over an arbitrary test object.
  have hmem : ∀ {U : Over (Spec (CommRingCat.of ↥𝒪[F]))} (x : U ⟶ L.group.X),
      x ∈ (SubgroupFunctor.range i').carrier U ↔
        x ≫ (p ≫ j).hom.hom ∈ (SubgroupFunctor.range φT.hom).carrier U := by
    intro U x
    rw [← hrange]
    change x ≫ p.hom.hom ∈ (SubgroupFunctor.range iA).carrier U ↔ _
    rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y ≫ a.hom.hom, ?_⟩
      rw [Category.assoc, ← Grp.comp_hom_hom, ha, Grp.comp_hom_hom, ← Category.assoc, hy,
        Grp.comp_hom_hom, Category.assoc]
    · rintro ⟨y, hy⟩
      have h1 : x ≫ (p ≫ j).hom.hom ∈
          (SubgroupFunctor.range (a ≫ φT.hom)).carrier U := by
        rw [range_commutativeSubgroupIntersection]
        exact ⟨SubgroupFunctor.mem_range.2 ⟨y, hy⟩,
          SubgroupFunctor.mem_range.2 ⟨x ≫ p.hom.hom, by rw [Grp.comp_hom_hom, Category.assoc]⟩⟩
      obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.1 h1
      refine ⟨z, ?_⟩
      rw [← cancel_mono j.hom.hom, Category.assoc, ← Grp.comp_hom_hom, ← ha, hz,
        Grp.comp_hom_hom, Category.assoc]
  set x := L.genericPointMulEquiv (SeparableClosure F) c with hx
  have hxf : x ≫ (p ≫ j).hom.hom = M.genericPointMulEquiv (SeparableClosure F)
      (C.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F)) c) := by
    rw [L.genericPointMulEquiv_naturality (SeparableClosure F) φ c, hφ]
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨τ, hτ⟩
    have h2 : x ∈ (SubgroupFunctor.range i').carrier _ := by
      rw [hmem, hxf, ← hτ, 𝒯.genericPointMulEquiv_naturality (SeparableClosure F) φT τ]
      exact SubgroupFunctor.mem_range.2 ⟨_, rfl⟩
    obtain ⟨y, hy⟩ := h2
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, hy⟩
    have h2 : x ∈ (SubgroupFunctor.range i').carrier _ := ⟨y, hy.symm⟩
    rw [hmem, hxf] at h2
    obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.1 h2
    refine ⟨(𝒯.genericPointMulEquiv (SeparableClosure F)).symm z, ?_⟩
    apply (M.genericPointMulEquiv (SeparableClosure F)).injective
    rw [𝒯.genericPointMulEquiv_naturality (SeparableClosure F) φT, MulEquiv.apply_symm_apply]
    exact hz

end Langlands.Endoscopy.Weighted
