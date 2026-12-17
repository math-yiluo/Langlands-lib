import Langlands.Ngo.PartialPrincipalTorus
import Langlands.GroupScheme.Torus.WeightDecomposition

/-! # Detecting the simple characters of a partial sum -/

universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (S : Finset p.base.support)

/-- Each simple root has height one, so its pinned vector lies in the first grade. -/
theorem partialPrincipalPlus_mem_grade :
    partialPrincipalPlus p S ∈ principalGrade p 1 := by
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [principalGrade, ite_eq_right one_ne_zero]
  exact Submodule.mem_iSup_of_mem a.val (Submodule.mem_iSup_of_mem
    (RootPairing.Base.height_one_of_mem_support a.property) (p.pinning.rootVector_mem a))

/-- The pinned vectors lie in distinct character spaces of the split torus. -/
theorem pinnedVectors_linearIndependent :
    LinearIndependent k p.pinning.rootVector := by
  classical
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  have h := (isInternal_weightSpace_of_isSplitTorus k G p.torus
    p.isSplitTorus p.inclusion).submodule_iSupIndep
  have hf : Function.Injective (fun a : p.base.support => p.rootDatum.root a) :=
    p.rootDatum.root.injective.comp Subtype.val_injective
  exact (h.comp hf).linearIndependent _ p.pinning.rootVector_mem p.pinning.rootVector_ne_zero

private theorem value_eq_one_iff {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (χ : characterLattice T) {A : Type u} [CommRing A] [Algebra k A]
    (t : Lie.AffinePoints T.toGrp A) :
    Lie.characterValue χ t = 1 ↔ t ≫ (CommGroupScheme.groupHom χ).hom.hom = 1 := by
  let e := Gm.affinePointsEquiv (R := CommRingCat.of A)
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))).hom
  exact (show e _ = 1 ↔ _ from (e.map_eq_one_iff))

/-- The simple characters in `S` being trivial on `t` ensures fixation after
every affine pullback, even for a nonaffine test scheme `U`. -/
theorem partialPrincipalPlus_fixed {U : Over (Spec (CommRingCat.of k))}
    (t : U ⟶ p.torus.toGrp.X)
    (ht : ∀ a ∈ S, t ≫ (CommGroupScheme.groupHom (p.rootDatum.root a)).hom.hom = 1) :
    t ≫ p.inclusion.hom.hom ∈
      (Lie.elementCentralizer G (partialPrincipalPlus p S).toMul).carrier U := by
  intro A _ _ f
  rw [← Category.assoc, Lie.commute_constant_iff]
  apply Additive.ofMul.injective
  change adjoint G A ((f ≫ t) ≫ p.inclusion.hom.hom)
    (lieKernelMapLinear G (Algebra.ofId k A) (partialPrincipalPlus p S)) =
    lieKernelMapLinear G (Algebra.ofId k A) (partialPrincipalPlus p S)
  simp only [partialPrincipalPlus, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h := p.pinning.rootVector_mem a A (f ≫ t)
  have hv : Lie.characterValue (p.rootDatum.root a) (f ≫ t) = 1 := by
    rw [value_eq_one_iff, Category.assoc, ht a ha, MonObj.comp_one]
  rw [hv, Units.val_one, one_smul] at h
  exact h

/-- Over the base field, compare the coefficients of the pinned vectors in
the sum and its image under the adjoint action. -/
theorem partialPrincipalPlus_character (t : Lie.AffinePoints p.torus.toGrp k)
    (ht : t ≫ p.inclusion.hom.hom ∈
      (Lie.elementCentralizer G (partialPrincipalPlus p S).toMul).carrier _) :
    ∀ a ∈ S, t ≫ (CommGroupScheme.groupHom (p.rootDatum.root a)).hom.hom = 1 := by
  let c (a : p.base.support) := (Lie.characterValue (p.rootDatum.root a) t : k)
  have hid (x : Additive (lieKernel G k)) :
      lieKernelMapLinear G (Algebra.ofId k k) x = x := by
    apply Additive.toMul.injective
    exact lieKernelMap_id G x.toMul
  have hsum : ∑ a ∈ S, c a • p.pinning.rootVector a = partialPrincipalPlus p S := by
    have h := (Lie.mem_elementCentralizer_adjoint_iff G _ _).mp ht
    change adjoint G k (t ≫ p.inclusion.hom.hom)
      (lieKernelMapLinear G (Algebra.ofId k k) (partialPrincipalPlus p S)) =
      lieKernelMapLinear G (Algebra.ofId k k) (partialPrincipalPlus p S) at h
    rw [hid] at h
    refine Eq.trans ?_ h
    rw [partialPrincipalPlus, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he := p.pinning.rootVector_mem a k t
    rw [hid] at he
    exact he.symm
  have hzero : ∑ a ∈ S, (c a - 1) • p.pinning.rootVector a = 0 := by
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib, hsum, partialPrincipalPlus, sub_self]
  intro a ha
  have hc := sub_eq_zero.mp ((linearIndependent_iff'.mp (pinnedVectors_linearIndependent p))
    S (fun a => c a - 1) hzero a ha)
  have hu : Lie.characterValue (p.rootDatum.root a) t = 1 := Units.ext hc
  exact (value_eq_one_iff _ _).mp hu

/-- The height and torus stabilizer equations of the partial pinned sum. -/
theorem partialPrincipalTorus : PartialPrincipalTorusStatement.{u} := by
  intro k _ G _ p S
  exact ⟨partialPrincipalPlus_mem_grade p S, partialPrincipalPlus_fixed p S,
    partialPrincipalPlus_character p S⟩

end Langlands.Ngo

#print axioms Langlands.Ngo.partialPrincipalTorus
