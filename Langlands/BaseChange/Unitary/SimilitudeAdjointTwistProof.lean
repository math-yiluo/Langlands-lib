import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility
import Langlands.GroupScheme.Torus.InducedQuotientPointSurjectivityProof
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Rational.TorusSplitPart
import Langlands.GroupScheme.Reductive.CenterCharacterMultiples
import Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerProof
import Langlands.GroupScheme.IntegralModel.CharacterValuationBound
import Langlands.Geometry.Building.Kottwitz.CocenterCharacters
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeGeometry
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Rational.A2OrbitGeneration
import Langlands.Representation.Exponents.UnramifiedTwistRadicals
import Langlands.Group.UnitaryCharacterExtension
import Langlands.BaseChange.Unitary.PrincipalSeriesInflation
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.Representation.Aubert.General.RationalPointSecondCountable
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.Geometry.Building
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

/-- Surjectivity on rational points follows from surjectivity on coefficient points. -/
theorem rationalPoints_map_surjective_of_affine {k : Type u} [Field k]
    {H H' : GroupScheme (Spec (CommRingCat.of k))}
    (f : H ⟶ H') (hf : Function.Surjective (H.affinePointsTarget f (CommAlgCat.of k k))) :
    Function.Surjective (rationalPoints.map f) := by
  intro y
  obtain ⟨x, hx⟩ := hf (GaloisPointComparison.rationalCoeffEquiv k H' y)
  refine ⟨(GaloisPointComparison.rationalCoeffEquiv k H).symm x, ?_⟩
  apply (GaloisPointComparison.rationalCoeffEquiv k H').injective
  rw [GaloisPointComparison.rationalCoeffEquiv_map, MulEquiv.apply_symm_apply, hx]

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {A : Type u} [Group A] [TopologicalSpace A] {B : BorelData G} {BA : BorelData A}

namespace RationalBorelModel

/-- The torus point map is onto the point torus. -/
theorem torusPoints_surjective (M : RationalBorelModel k B) :
    Function.Surjective M.torusPoints := by
  rintro ⟨t, ht⟩
  rw [← M.torus_eq] at ht
  obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := ht
  exact ⟨x, rfl⟩

end RationalBorelModel

namespace RationalBorelModel

variable (M : RationalBorelModel k B)

/-- The integral torus, read as an integral model of the generic maximal torus. -/
def torusModel : IntegralModel ↥𝒪[k] k M.torus.toGrp where
  group := M.integralTorus.toGrp
  affine := M.integralTorus_closed.isAffineHom
  flat := by
    have := M.integralTorus_isTorus.smooth
    infer_instance
  finiteType := by
    have := M.integralTorus_isTorus.smooth
    infer_instance
  genericIso :=
    { hom := CommGroupScheme.groupHom M.integralTorusGenericIso.hom
      inv := CommGroupScheme.groupHom M.integralTorusGenericIso.inv
      hom_inv_id := congrArg Additive.toMul M.integralTorusGenericIso.hom_inv_id
      inv_hom_id := congrArg Additive.toMul M.integralTorusGenericIso.inv_hom_id }

/-- The integral torus inclusion is a model homomorphism over the generic torus inclusion. -/
def torusModelHom : M.torusModel.Hom M.model (M.torusToBorel ≫ M.borelMap) where
  hom := M.integralTorusToBorel ≫ M.integralBorelMap.hom
  generic_comm := by
    change (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] k)).map
        (M.integralTorusToBorel ≫ M.integralBorelMap.hom) ≫ M.model.genericIso.hom =
      CommGroupScheme.groupHom M.integralTorusGenericIso.hom ≫ M.torusToBorel ≫ M.borelMap
    rw [Functor.map_comp, Category.assoc, M.integralBorelMap.generic_comm, ← Category.assoc,
      M.integralTorus_generic]
    exact Category.assoc _ _ _

/-- Points of the generic torus with unit values under every rational character are integral
points of the integral torus. -/
theorem mem_torusModel_integralPoints {t : rationalPoints M.torus.toGrp}
    (ht : t ∈ Plancherel.rationalCommonNormKernel M.torus.toGrp) :
    t ∈ M.torusModel.integralPoints := by
  have hL : IsConnectedReductive M.torus.toGrp :=
    M.isBorelPair.2.1.isConnectedReductive_of_fieldSplitting
  have hspecial : IsTorus ((GroupScheme.baseChange
      (Spec.algebraMap ↥𝒪[k] 𝓀[k])).obj M.torusModel.group) :=
    (M.integralTorus_isTorus.baseChange (Spec.algebraMap ↥𝒪[k] 𝓀[k])).isTorus
  obtain ⟨I, hI, e, he, hiso⟩ :=
    M.torusModel.exists_isIso_genericSplitTorusHom_baseChangeUnramified hL hspecial
  let := Fintype.ofFinite I
  have : IsAffineHom M.torus.toGrp.X.hom := hL.isAffineHom
  have : IsAffine M.torus.toGrp.X.left := isAffine_of_isAffineHom M.torus.toGrp.X.hom
  have hw : GaloisPointComparison.rationalExtend k (LocalGalois.Separable.inertiaFixedField k)
      M.torus.toGrp t ∈
      characterValuationKernel (MaximalUnramified.valuation k)
        (GaloisPointComparison.baseChanged k (LocalGalois.Separable.inertiaFixedField k)
          M.torus.toGrp) := by
    have hw0 : t ∈
        (characterValuationKernel (LocalGalois.Separable.fixedFieldValuation k)
          (GaloisPointComparison.baseChanged k (UnramifiedClosure k) M.torus.toGrp)).comap
            (GaloisPointComparison.rationalExtend k (UnramifiedClosure k) M.torus.toGrp) := by
      rw [characterValuationKernelDescent_proof k M.torus.toGrp]
      exact ht
    rw [Subgroup.mem_comap, mem_characterValuationKernel] at hw0
    rw [mem_characterValuationKernel]
    intro χ
    exact ((MaximalUnramified.valuation_isEquiv k).eq_one_iff_eq_one).2 (hw0 χ)
  exact IntegralModel.mem_integralPoints_of_rationalExtend_mem_characterValuationKernel
    M.torusModel e he hw

/-- Bounded points of the generic torus land in the torus level. -/
theorem torusPoints_mem_torusLevel {t : rationalPoints M.torus.toGrp}
    (ht : t ∈ characterValuationKernel (ValuativeRel.valuation k) M.torus.toGrp) :
    M.torusPoints t ∈ B.torusLevel.subgroup := by
  rw [characterValuationKernel_eq_rationalCommonNormKernel] at ht
  have h := M.torusModelHom.map_mem_integralPoints (M.mem_torusModel_integralPoints ht)
  change (M.points (rationalPoints.map (M.torusToBorel ≫ M.borelMap) t) : G) ∈
    B.level.subgroup
  rw [← M.level_eq]
  exact ⟨_, h, rfl⟩

/-- The bounded part `G(k)^1` of the ambient group: points on which every rational character
has valuation one. -/
def boundedSubgroup : Subgroup G :=
  (characterValuationKernel (ValuativeRel.valuation k) M.group).map M.points.toMonoidHom

theorem mem_boundedSubgroup {x : G} :
    x ∈ M.boundedSubgroup ↔
      M.points.symm x ∈ characterValuationKernel (ValuativeRel.valuation k) M.group := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨_, hx, by simp⟩

/-- The level lies in the bounded part. -/
theorem level_le_boundedSubgroup : B.level.subgroup ≤ M.boundedSubgroup := by
  have : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  rw [← M.level_eq]
  exact Subgroup.map_mono
    (M.model.integralPoints_le_characterValuationKernel fun r => r.property)

/-- The unipotent radical lies in the bounded part. -/
theorem radical_le_boundedSubgroup : B.borel.U ≤ M.boundedSubgroup := by
  rw [← M.radical_eq]
  refine Subgroup.map_mono ?_
  rintro _ ⟨r, rfl⟩
  rw [characterValuationKernel_eq_rationalCommonNormKernel]
  exact Aubert.General.RepresentedParabolic.map_mem_rationalCommonNormKernel_of_isUnipotent _
    M.isRadical.1.isUnipotent r

/-- The torus point map is injective. -/
theorem torusPoints_injective : Function.Injective M.torusPoints := by
  intro x y h
  have hc := M.isBorelPair.2.2.1
  have : IsClosedImmersion (M.torusToBorel ≫ M.borelMap).hom.hom.left := hc
  apply rationalPoints_map_injective_of_mono (M.torusToBorel ≫ M.borelMap)
  exact M.points.injective (congrArg Subtype.val h)

include M in
/-- The ambient group is second countable. -/
theorem secondCountableTopology_group : SecondCountableTopology G := by
  have : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : TopologicalSpace (rationalPoints M.group) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology k M.group.X
  have hM : IsHomeomorph M.points := M.topology
  have : SecondCountableTopology (rationalPoints M.group) :=
    Aubert.General.RationalPointFamily.reductiveRationalPoint_secondCountable k M.group M.reductive
  exact (hM.homeomorph M.points).symm.secondCountableTopology

include M in
/-- The ambient group is Hausdorff. -/
theorem t2Space_group : T2Space G := by
  have : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : TopologicalSpace (rationalPoints M.group) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology k M.group.X
  have hM : IsHomeomorph M.points := M.topology
  have : T2Space (rationalPoints M.group) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space k M.group
  exact (hM.homeomorph M.points).t2Space

end RationalBorelModel

namespace AdjointComparison

variable {M : RationalBorelModel k B} {MA : RationalBorelModel k BA}
variable (Q : AdjointComparison M MA)

/-- The adjoint quotient is an fppf quotient by the image of the induced centre. -/
theorem quotient_isFppfQuotient :
    RelativeRoot.IsFppfQuotient
      (SubgroupFunctor.range (Q.centerToTorus ≫ M.torusToBorel ≫ M.borelMap)) Q.quotient :=
  ⟨Q.isAdjointQuotient.flat, Q.isAdjointQuotient.surjective,
    Q.isAdjointQuotient.locallyOfFinitePresentation,
    Q.isAdjointQuotient.kernel_range_eq_center.trans Q.centerInGroup.2.symm⟩

theorem rationalPoints_quotient_surjective :
    Function.Surjective (rationalPoints.map Q.quotient) :=
  rationalPoints_map_surjective_of_affine _
    (inducedTorusQuotientPointSurjectivity k k Q.center M.group MA.group _ Q.quotient
      Q.center_induced Q.centerInGroup.1 Q.centerInGroup.isCentral M.reductive MA.reductive
      Q.quotient_isFppfQuotient)

theorem pG_surjective : Function.Surjective Q.pG := by
  intro a
  obtain ⟨x, hx⟩ := Q.rationalPoints_quotient_surjective (MA.points.symm a)
  refine ⟨M.points x, ?_⟩
  simp [pG, hx]

theorem rationalPoints_quotientTorus_surjective :
    Function.Surjective (rationalPoints.map Q.quotientTorus) :=
  rationalPoints_map_surjective_of_affine _
    (inducedTorusQuotientPointSurjectivity k k Q.center M.torus.toGrp MA.torus.toGrp
      Q.centerToTorus Q.quotientTorus Q.center_induced Q.centerInTorus
      (isCentral_to_commGroupScheme _)
      M.isBorelPair.2.1.isConnectedReductive_of_fieldSplitting
      MA.isBorelPair.2.1.isConnectedReductive_of_fieldSplitting Q.quotientTorus_fppf)

theorem pT_surjective : Function.Surjective Q.pT := by
  intro y
  obtain ⟨x', rfl⟩ := MA.torusPoints_surjective y
  obtain ⟨x, rfl⟩ := Q.rationalPoints_quotientTorus_surjective x'
  exact ⟨M.torusPoints x, by simpa using DFunLike.congr_fun Q.pT_on_points x⟩

/-- The actual cocentre of the group, packaged for the cocentre character comparison. -/
def cocenterData : Kottwitz.Cocenter k M.group where
  torus := Q.cocenter
  quotient := Q.cocenterQuotient
  isTorus := Q.cocenterTorus
  isQuotient := Q.isDerived.2 ▸ Q.cocenter_fppf

/-- **Boundedness of the centre.** If a point of the centre has the same cocentre image as a
bounded element of the group, its image in the point torus lies in the torus level. -/
theorem torusPoints_center_mem_torusLevel (z : rationalPoints Q.center.toGrp) {x : G}
    (hx : x ∈ M.boundedSubgroup)
    (hzx : Q.cG x = Q.cG (M.torusPoints (rationalPoints.map Q.centerToTorus z))) :
    M.torusPoints (rationalPoints.map Q.centerToTorus z) ∈ B.torusLevel.subgroup := by
  set v := ValuativeRel.valuation k
  obtain ⟨y, hyv, rfl⟩ := hx
  have hkey := (Q.cocenterData.characterValuationKernel_eq_comap M.reductive v)
  have hg : rationalPoints.map (Q.centerToTorus ≫ M.torusToBorel ≫ M.borelMap) z ∈
      characterValuationKernel v M.group := by
    rw [hkey, Subgroup.mem_comap]
    rw [hkey, SetLike.mem_coe, Subgroup.mem_comap] at hyv
    have h := hzx
    simp only [cG, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] at h
    have hpt : M.points.symm (M.torusPoints (rationalPoints.map Q.centerToTorus z) : G) =
        rationalPoints.map (Q.centerToTorus ≫ M.torusToBorel ≫ M.borelMap) z := by
      change M.points.symm (M.points _) = _
      rw [MulEquiv.symm_apply_apply]
      rfl
    rw [hpt] at h
    change rationalPoints.map Q.cocenterQuotient _ ∈ characterValuationKernel v Q.cocenter.toGrp
    rw [← h]
    exact hyv
  have hz : z ∈ characterValuationKernel v Q.center.toGrp :=
    characterValuationKernel_comap_center_le M.reductive Q.centerInGroup
      Q.center_induced.isTorus v hg
  exact M.torusPoints_mem_torusLevel
    (map_characterValuationKernel_le v Q.centerToTorus ⟨z, hz, rfl⟩)

/-- Points of the torus killed by the torus quotient come from the centre. -/
theorem exists_center_of_pT_eq_one {m : B.borel.M} (hm : Q.pT m = 1) :
    ∃ z : rationalPoints Q.center.toGrp,
      M.torusPoints (rationalPoints.map Q.centerToTorus z) = m := by
  obtain ⟨x, rfl⟩ := M.torusPoints_surjective m
  have h1 : rationalPoints.map Q.quotientTorus x = 1 := by
    apply MA.torusPoints_injective
    rw [map_one]
    have h := DFunLike.congr_fun Q.pT_on_points x
    simp only [MonoidHom.comp_apply] at h
    rw [← h, hm]
  have h2 : x ∈ (SubgroupFunctor.range (kernelι Q.quotientTorus)).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))) :=
    (mem_range_kernelι_iff Q.quotientTorus x).2 h1
  rw [Q.quotientTorus_fppf.2.2.2] at h2
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp h2
  exact ⟨z, congrArg M.torusPoints hz⟩

/-- **Choice of the cocentre character.** A unitary character of the cocentre, trivial on the
image of the bounded part, agreeing with `χ` on the image of the centre. -/
theorem exists_cocenter_character (χ : B.UnramifiedCharacter) (hχ : χ.IsUnitary) :
    ∃ ξc : rationalPoints Q.cocenter.toGrp →* ℂˣ, (∀ d, ‖(ξc d : ℂ)‖ = 1) ∧
      (∀ x ∈ M.boundedSubgroup, ξc (Q.cG x) = 1) ∧
      ∀ z : rationalPoints Q.center.toGrp,
        ξc (Q.cG (M.torusPoints (rationalPoints.map Q.centerToTorus z))) =
          χ.toMonoidHom (M.torusPoints (rationalPoints.map Q.centerToTorus z)) := by
  obtain ⟨ξc, h1, h2, h3⟩ := Langlands.Group.UnitaryCharacterExtension.exists_unitary_extension
    (Q.cG.comp M.boundedSubgroup.subtype)
    (Q.cG.comp (B.borel.M.subtype.comp (M.torusPoints.comp (rationalPoints.map Q.centerToTorus))))
    (χ.toMonoidHom.comp (M.torusPoints.comp (rationalPoints.map Q.centerToTorus)))
    (fun z => hχ _) (by
      rintro z ⟨⟨x, hx⟩, hxz⟩
      exact χ.trivial_on_level (Q.torusPoints_center_mem_torusLevel z hx hxz))
  exact ⟨ξc, h1, fun x hx => h2 ⟨x, hx⟩, h3⟩

/-- **Descent of the inducing character.** After dividing by a unitary cocentre character, the
inducing character factors through the torus quotient as an unramified unitary character. -/
theorem exists_descended_character (χ : B.UnramifiedCharacter) (hχ : χ.IsUnitary) :
    ∃ (ξc : rationalPoints Q.cocenter.toGrp →* ℂˣ) (ψ : BA.UnramifiedCharacter),
      (∀ d, ‖(ξc d : ℂ)‖ = 1) ∧ ψ.IsUnitary ∧
      (∀ x ∈ M.boundedSubgroup, ξc (Q.cG x) = 1) ∧
      χ.toMonoidHom = ((ξc.comp Q.cG).comp B.borel.M.subtype) * ψ.toMonoidHom.comp Q.pT := by
  obtain ⟨ξc, h1, h2, h3⟩ := Q.exists_cocenter_character χ hχ
  set ξ := (ξc.comp Q.cG).comp B.borel.M.subtype with hξ
  let ψ0 : B.borel.M →* ℂˣ := χ.toMonoidHom * ξ⁻¹
  have hker : Q.pT.ker ≤ ψ0.ker := by
    intro m hm
    obtain ⟨z, rfl⟩ := Q.exists_center_of_pT_eq_one hm
    rw [MonoidHom.mem_ker]
    change _ * (ξc (Q.cG ((M.torusPoints (rationalPoints.map Q.centerToTorus z) :
      B.borel.M) : G)))⁻¹ = 1
    rw [h3 z, mul_inv_cancel]
  let ψ1 : BA.borel.M →* ℂˣ := Q.pT.liftOfRightInverse (Function.surjInv Q.pT_surjective)
    (Function.rightInverse_surjInv _) ⟨ψ0, hker⟩
  have hψ1 : ψ1.comp Q.pT = ψ0 := Q.pT.liftOfRightInverse_comp _ _ _
  have hψ1' : ∀ m, ψ1 (Q.pT m) = χ.toMonoidHom m * (ξ m)⁻¹ := fun m =>
    DFunLike.congr_fun hψ1 m
  have hbd : ∀ m : B.borel.M, m ∈ B.torusLevel.subgroup → ξ m = 1 := fun m hm =>
    h2 _ (M.level_le_boundedSubgroup hm)
  refine ⟨ξc, ⟨ψ1, ?_⟩, h1, ?_, h2, ?_⟩
  · rw [← Q.pT_torusLevel]
    rintro _ ⟨m, hm, rfl⟩
    rw [MonoidHom.mem_ker, hψ1', χ.trivial_on_level hm, hbd m hm, inv_one, mul_one]
  · intro a
    obtain ⟨m, rfl⟩ := Q.pT_surjective a
    change ‖((ψ1 (Q.pT m) : ℂˣ) : ℂ)‖ = 1
    rw [hψ1', Units.val_mul, norm_mul, hχ m, Units.val_inv_eq_inv_val, norm_inv]
    change 1 * ‖((ξc (Q.cG m) : ℂˣ) : ℂ)‖⁻¹ = 1
    rw [h1, inv_one, one_mul]
  · change χ.toMonoidHom = ξ * ψ1.comp Q.pT
    rw [hψ1]
    ext m
    change (χ.toMonoidHom m : ℂ) = ((ξ m * (χ.toMonoidHom m * (ξ m)⁻¹) : ℂˣ) : ℂ)
    rw [mul_left_comm, mul_inv_cancel, mul_one]

/-- The kernel of the group quotient lies in the maximal torus. -/
theorem mem_torus_of_pG_eq_one {x : G} (hx : Q.pG x = 1) : x ∈ B.borel.M := by
  have h1 : rationalPoints.map Q.quotient (M.points.symm x) = 1 := by
    apply MA.points.injective
    rw [map_one]
    exact hx
  have h2 : M.points.symm x ∈ (SubgroupFunctor.range (kernelι Q.quotient)).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))) :=
    (mem_range_kernelι_iff Q.quotient _).2 h1
  rw [Q.quotient_isFppfQuotient.2.2.2] at h2
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp h2
  rw [← M.torus_eq]
  refine ⟨_, ⟨rationalPoints.map Q.centerToTorus z, rfl⟩, ?_⟩
  change M.points (z ≫ (Q.centerToTorus ≫ M.torusToBorel ≫ M.borelMap).hom.hom) = x
  rw [hz, MulEquiv.apply_symm_apply]

/-- The group quotient on the points of the unipotent radical. -/
theorem pG_radical (r : rationalPoints M.radical) :
    Q.pG (M.points (rationalPoints.map (M.radicalMap ≫ M.borelMap) r)) =
      MA.points (rationalPoints.map (MA.radicalMap ≫ MA.borelMap)
        (rationalPoints.map Q.radicalIso.hom r)) := by
  have h : M.radicalMap ≫ M.borelMap ≫ Q.quotient =
      Q.radicalIso.hom ≫ MA.radicalMap ≫ MA.borelMap := by
    rw [Q.borel_square, ← Category.assoc, Q.radical_square, Category.assoc]
  change MA.points (rationalPoints.map Q.quotient (M.points.symm (M.points _))) = _
  rw [MulEquiv.symm_apply_apply]
  have := congrArg (fun f : M.radical ⟶ MA.group => MA.points (rationalPoints.map f r)) h
  simpa [rationalPoints.map_apply, Category.assoc] using this

theorem pG_mem_radical {u : G} (hu : u ∈ B.borel.U) : Q.pG u ∈ BA.borel.U := by
  rw [← M.radical_eq] at hu
  obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hu
  rw [← MA.radical_eq]
  exact ⟨_, ⟨rationalPoints.map Q.radicalIso.hom r, rfl⟩, (Q.pG_radical r).symm⟩

theorem exists_radical_pG {v : A} (hv : v ∈ BA.borel.U) : ∃ u ∈ B.borel.U, Q.pG u = v := by
  rw [← MA.radical_eq] at hv
  obtain ⟨_, ⟨r', rfl⟩, rfl⟩ := hv
  obtain ⟨r, rfl⟩ := (rationalPoints.mapEquiv Q.radicalIso).surjective r'
  rw [← M.radical_eq]
  exact ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, Q.pG_radical r⟩

theorem pG_torus (m : B.borel.M) : ((Q.pT m : BA.borel.M) : A) = Q.pG m := by
  obtain ⟨x, rfl⟩ := M.torusPoints_surjective m
  exact (Q.pG_on_torus x).symm

/-- The group quotient is continuous. -/
theorem continuous_pG : Continuous Q.pG := by
  have : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  have : IsAffineHom MA.group.X.hom := MA.reductive.isAffineHom
  have : IsAffine MA.group.X.left := isAffine_of_isAffineHom MA.group.X.hom
  let : TopologicalSpace (rationalPoints M.group) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology k M.group.X
  let : TopologicalSpace (rationalPoints MA.group) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology k MA.group.X
  have hM : IsHomeomorph M.points := M.topology
  have hMA : IsHomeomorph MA.points := MA.topology
  have hq : Continuous (rationalPoints.map Q.quotient) :=
    Langlands.AlgebraicGeometry.PointTopology.continuous_rationalPointMap k Q.quotient.hom.hom
  have hsymm : Continuous M.points.symm := by
    have h := (hM.homeomorph M.points).symm.continuous
    convert h using 1
    funext x
    apply M.points.injective
    rw [MulEquiv.apply_symm_apply]
    exact ((hM.homeomorph M.points).apply_symm_apply x).symm
  exact hMA.continuous.comp (hq.comp hsymm)

end AdjointComparison

section Target

variable (M : RationalBorelModel k B) (MA : RationalBorelModel k BA)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
  [IsTopologicalGroup A] [LocallyCompactSpace A]

/-- **S6(i).** For a central quotient with induced kernel, both point maps are surjective, a
unitary unramified inducing character splits as a unitary cocentre character times the pullback
of a unitary unramified character of the adjoint torus, and the correspondingly twisted principal
series is the inflation of the adjoint one. -/
theorem inducedCenterAdjointTwist (Q : AdjointComparison M MA) :
    InducedCenterAdjointTwist M MA Q := by
  refine ⟨Q.pG_surjective, Q.pT_surjective, fun χ hχ => ?_⟩
  obtain ⟨ξc, ψ, h1, hψ, h2, hfac⟩ := Q.exists_descended_character χ hχ
  refine ⟨ξc, ψ, h1, hψ, ?_⟩
  intro ξ
  refine ⟨fun x hx => h2 x (M.level_le_boundedSubgroup hx), hfac, ?_⟩
  have := M.secondCountableTopology_group
  have := MA.t2Space_group
  exact nonempty_equiv_twist_principalSeries Q.pG Q.continuous_pG Q.pG_surjective Q.pT
    Q.pT_surjective Q.pG_torus (fun u hu => Q.pG_mem_radical hu)
    (fun v hv => Q.exists_radical_pG hv) (fun x hx => Q.mem_torus_of_pG_eq_one hx) χ ψ ξ
    (fun u hu => h2 u (M.radical_le_boundedSubgroup hu))
    (fun x hx => h2 x (M.level_le_boundedSubgroup hx)) hfac

end Target

end Langlands.BaseChange.Unitary.PrincipalSeries
