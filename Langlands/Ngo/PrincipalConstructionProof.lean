import Langlands.Ngo.PrincipalRootBracketProof
import Langlands.GroupScheme.Derived.SplitTorusCommutators
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Langlands.GroupScheme.Rational.LeviCocharacterLieWeightBasis
import Langlands.GroupScheme.SplitExistence.ShortRoots

/-! # A principal triple from the sum of the positive coroots -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The pinned cocharacter evaluates to twice the height on the entire root system. -/
theorem pairing_principalCocharacter (a : p.rootIndex) :
    latticePairing p.torus (p.rootDatum.root a) (principalCocharacter p) =
      2 * p.base.height a := by
  classical
  let := Fintype.ofFinite p.rootIndex
  have := p.isReduced
  have hpair (x : characterLattice p.torus) :
      latticePairing p.torus x (principalCocharacter p) =
        SplitExistence.posCorootSum p.base x := by
    rw [← p.isRootDatum.1]
    change p.rootDatum.toLinearMap x
      (∑ j : p.rootIndex, if 0 < p.base.height j then p.rootDatum.coroot j else 0) =
      ∑ j ∈ Finset.univ.filter p.base.IsPos, p.rootDatum.toLinearMap x (p.rootDatum.coroot j)
    rw [map_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp only [RootPairing.Base.isPos_iff]
    split <;> simp
  obtain ⟨c, -, -, hc⟩ := p.base.exists_root_eq_sum_int a
  rw [hpair, RootPairing.Base.height_eq_sum hc, hc, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_zsmul, SplitExistence.posCorootSum_root p.base hj, smul_eq_mul, mul_comm]

private theorem principalH_weight (χ : characterLattice p.torus)
    {x : Additive (lieKernel G k)} (hx : x ∈ weightSpace p.inclusion χ) :
    ⁅principalH p, x⁆ = (latticePairing p.torus χ (principalCocharacter p) : k) • x := by
  have := p.isConnectedReductive.smooth
  apply Lie.lie_cocharacterLieVector_of_mem_weightSpace
  rw [latticePairing_apply, Gm.powerHom_gmEndEquiv]
  intro A _ _ t
  have h := hx A (t ≫ (CommGroupScheme.groupHom (principalCocharacter p)).hom.hom)
  rw [← Lie.characterValue_comp] at h
  simpa only [Grp.comp_hom_hom, Category.assoc] using h

/-- The differential of the pinned cocharacter has eigenvalue `2n` on height `n`. -/
theorem lie_principalH_of_mem_principalGrade (n : ℤ) (x : Additive (lieKernel G k))
    (hx : x ∈ principalGrade p n) : ⁅principalH p, x⁆ = (2 * (n : k)) • x := by
  by_cases hn : n = 0
  · subst n
    have : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
    rw [principalGrade, ite_eq_left rfl, SubgroupFunctor.lie_eq_range _ k p.inclusion
      ⟨p.isMaximalTorus.2.1.mono_overHom, rfl⟩] at hx
    obtain ⟨y, rfl⟩ := hx
    have h := principalH_weight p 0 (Lie.targetMap_mem_weightSpace_zero p.inclusion y.toMul)
    simpa only [map_zero, LinearMap.zero_apply, Int.cast_zero, mul_zero] using! h
  · rw [principalGrade, ite_eq_right hn] at hx
    let E := Module.End.eigenspace (LieAlgebra.ad k _ (principalH p)) (2 * (n : k))
    have hle : (⨆ (i : p.rootIndex) (_ : p.base.height i = n),
        weightSpace p.inclusion (p.rootDatum.root i)) ≤ E := by
      refine iSup_le fun i => iSup_le fun hi => ?_
      intro y hy
      apply Module.End.mem_eigenspace_iff.mpr
      change ⁅principalH p, y⁆ = _
      rw [principalH_weight p _ hy, pairing_principalCocharacter p i, hi,
        Int.cast_mul, Int.cast_ofNat]
    exact Module.End.mem_eigenspace_iff.mp (hle hx)

private theorem principalH_toral :
    principalH p ∈ (SubgroupFunctor.range p.inclusion).lie k := by
  refine ⟨(Lie.cocharacterTangent (principalCocharacter p)).val, ?_⟩
  exact Category.assoc (Lie.gmInfinitesimal (k := k) 1).val
    (CommGroupScheme.groupHom (principalCocharacter p)).hom.hom p.inclusion.hom.hom

private theorem principalH_derived : principalH p ∈ (derivedSubgroup G).lie k := by
  have : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  intro D j hj hcomm
  have h : principalCocharacter p ∈ cocharactersLandingIn p.inclusion
      (SubgroupFunctor.range j) := by
    unfold principalCocharacter
    apply Submodule.sum_mem
    intro a _
    split
    · exact p.isRootDatum.coroot_mem_cocharactersLandingIn p.inclusion hj hcomm a
    · exact Submodule.zero_mem _
  exact h _ (Lie.gmInfinitesimal (k := k) 1).val

/-- Integral coefficients suffice, even if the simple coroots do not span the torus. -/
theorem principalCocharacter_expansion :
    ∃ c : p.base.support → ℤ,
      ∑ a : p.base.support, c a • p.rootDatum.coroot a = principalCocharacter p := by
  have h : principalCocharacter p ∈ Submodule.span ℤ
      (p.rootDatum.coroot '' (p.base.support : Set p.rootIndex)) := by
    unfold principalCocharacter
    apply Submodule.sum_mem
    intro a _
    split
    · exact p.base.coroot_mem_span_int a
    · exact Submodule.zero_mem _
  rw [Set.image_eq_range] at h
  exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp h

private theorem principalH_expansion (c : p.base.support → ℤ)
    (hc : ∑ a : p.base.support, c a • p.rootDatum.coroot a = principalCocharacter p) :
    ∑ a : p.base.support, c a • Lie.cocharacterLieVector
      (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion) = principalH p := by
  let d : cocharacterLattice p.torus →+ Additive (lieKernel G k) :=
    { toFun := fun ν => Lie.cocharacterLieVector (CommGroupScheme.groupHom ν ≫ p.inclusion)
      map_zero' := by
        apply Additive.toMul.injective
        apply Subtype.ext
        change (Lie.gmInfinitesimal (k := k) 1).val ≫
          (CommGroupScheme.groupHom (0 : cocharacterLattice p.torus) ≫ p.inclusion).hom.hom = 1
        rw [Grp.comp_hom_hom, ← Category.assoc, comp_groupHom_zero, MonObj.one_comp]
      map_add' := by
        intro ν v
        apply Additive.toMul.injective
        apply Subtype.ext
        let z := (Lie.gmInfinitesimal (k := k) 1).val
        change z ≫ (CommGroupScheme.groupHom (ν + v) ≫ p.inclusion).hom.hom =
          (z ≫ (CommGroupScheme.groupHom ν ≫ p.inclusion).hom.hom) *
          (z ≫ (CommGroupScheme.groupHom v ≫ p.inclusion).hom.hom)
        simp only [Grp.comp_hom_hom, ← Category.assoc, comp_groupHom_add, MonObj.mul_comp] }
  have hd := congrArg d hc
  simp only [map_sum, map_zsmul] at hd
  exact hd

private theorem mixed_simple_bracket (a b : p.base.support) (hne : b ≠ a)
    {y : Additive (lieKernel G k)} (hy : y ∈ weightSpace p.inclusion (-p.rootDatum.root a)) :
    ⁅p.pinning.rootVector b, y⁆ = 0 := by
  have := p.isConnectedReductive.smooth
  have hw := Lie.lie_mem_weightSpace_add p.inclusion (p.pinning.rootVector_mem b) hy
  rw [← sub_eq_add_neg] at hw
  by_contra h
  have hroot : p.rootDatum.root b - p.rootDatum.root a ∈ roots p.inclusion := by
    refine ⟨sub_ne_zero.mpr fun he => hne (Subtype.ext (p.rootDatum.root.injective he)), ?_⟩
    intro hbot
    rw [hbot, Submodule.mem_bot] at hw
    exact h hw
  rw [← p.isRootDatum.2.1] at hroot
  exact p.base.sub_notMem_range_root b.property a.property hroot

private theorem principalPlus_grade_one : principalPlus p ∈ principalGrade p 1 := by
  unfold principalPlus
  apply Submodule.sum_mem
  intro a _
  rw [principalGrade, ite_eq_right one_ne_zero]
  exact Submodule.mem_iSup_of_mem a.val (Submodule.mem_iSup_of_mem
    (p.base.height_one_of_mem_support a.property) (p.pinning.rootVector_mem a))

private theorem opposite_grade (a : p.base.support) {y : Additive (lieKernel G k)}
    (hy : y ∈ weightSpace p.inclusion (-p.rootDatum.root a)) :
    y ∈ principalGrade p (-1) := by
  let := p.rootDatum.indexNeg
  have h : p.base.height (-a.val) = -1 := by
    rw [p.base.height_reflectionPerm_self, p.base.height_one_of_mem_support a.property]
  rw [principalGrade, ite_eq_right (by decide : (-1 : ℤ) ≠ 0)]
  refine Submodule.mem_iSup_of_mem (-a.val) (Submodule.mem_iSup_of_mem h ?_)
  simpa using hy

/-- The positive coroot sum acts by twice the height and gives the toral entry
of a principal triple with the pinned raising element. -/
theorem principalConstruction : PrincipalConstructionStatement.{u} := by
  classical
  intro k _ G _ p hchar
  refine ⟨pairing_principalCocharacter p, lie_principalH_of_mem_principalGrade p, ?_⟩
  have hopp (a : p.base.support) : ∃ y ∈ weightSpace p.inclusion (-p.rootDatum.root a),
      ⁅p.pinning.rootVector a, y⁆ = Lie.cocharacterLieVector
        (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion) :=
    principalRootBracket k G p (hchar.resolve_left fun h => h.false a.val) a
  choose y hy hdiag using hopp
  obtain ⟨c, hc⟩ := principalCocharacter_expansion p
  let f := ∑ a : p.base.support, c a • y a
  have hf : f ∈ principalGrade p (-1) := by
    apply Submodule.sum_mem
    intro a _
    exact (principalGrade p (-1)).toAddSubgroup.zsmul_mem (opposite_grade p a (hy a)) (c a)
  refine ⟨f, hf, principalH_toral p, principalH_derived p, ?_, ?_, ?_, ?_⟩
  · simpa using lie_principalH_of_mem_principalGrade p 1 _ (principalPlus_grade_one p)
  · simpa using lie_principalH_of_mem_principalGrade p (-1) _ hf
  · unfold f
    rw [← principalH_expansion p c hc, lie_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [lie_zsmul, principalPlus, sum_lie, Finset.sum_eq_single_of_mem a ha, hdiag]
    exact fun b _ hba => mixed_simple_bracket p a b hba (hy a)
  · intro hempty
    exact Fintype.sum_empty _

end Langlands.Ngo
