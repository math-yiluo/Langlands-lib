import Langlands.Ngo.PrincipalBorel
import Langlands.GroupScheme.Rational.GeometricBorelOppositeCocharacter
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.AffineGeometricUnipotentRadical
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof
import Langlands.GroupScheme.Dynamic.LieProof
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights

/-! # The positive Borel and its radical from a split pinning -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private theorem principalBorel_represents :
    (Dynamic.parabolic p.positiveGm).IsRepresentedBy (principalBorelHom p) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact Dynamic.Affine.isRepresentedBy_parabolicHom _

private theorem iSup_positive_by_height {I L : Type*} [CompleteLattice L]
    (h : I → ℤ) (W : I → L) :
    (⨆ (i : I) (_ : 0 < h i), W i) = ⨆ (n : ℕ) (i : I) (_ : h i = (n : ℤ) + 1), W i := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => le_iSup_of_le (h i - 1).toNat ?_
    exact le_iSup₂_of_le i (by omega) le_rfl
  · refine iSup_le fun n => iSup₂_le fun i hi => ?_
    exact le_iSup₂_of_le i (by omega) le_rfl

/-- Grouping all strictly positive cocharacter weights by root height keeps
exactly the positive principal grades, whatever the positive scale. -/
private theorem positiveWeights_eq_positiveGrades :
    (⨆ n : ℕ, weightSpace p.positiveGm (Gm.powerHom _ (n + 1))) =
      ⨆ n : ℕ, principalGrade p (n + 1) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  rw [SplitPinning.positiveGm, iSup_nat_succ_weightSpace_cocharacter p.isSplitTorus,
    iSup_pos_weightSpace_eq_iSup_roots, ← p.isRootDatum.2.1, iSup_range]
  simp only [p.latticePairing_root_positiveCocharacter_pos_iff, RootPairing.Base.isPos_iff]
  rw [iSup_positive_by_height]
  refine iSup_congr fun n => ?_
  rw [principalGrade, ite_eq_right (by omega)]

/-- The tangent space of the contracted subgroup is the positive part. -/
theorem principalUnipotentLie_eq_iSup :
    principalUnipotentLie p = ⨆ n : ℕ, principalGrade p (n + 1) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  rw [principalUnipotentLie, p.isRepresentedBy_positiveUnipotentHom.2,
    ← positiveWeights_eq_positiveGrades p]
  apply Submodule.ext
  intro X
  exact (dynamicLie k G p.positiveGm X.toMul).2.2

/-- The additional weight zero of the parabolic is the whole torus tangent space. -/
theorem principalBorelLie_eq_iSup :
    principalBorelLie p = ⨆ n : ℕ, principalGrade p n := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  have hzero : weightSpace p.positiveGm (Gm.powerHom _ 0) = principalGrade p 0 := by
    rw [principalGrade, ite_eq_left rfl, ← p.centralizer_positiveGm]
    apply Submodule.ext
    intro X
    exact (dynamicLie k G p.positiveGm X.toMul).1.symm
  rw [principalBorelLie, (principalBorel_represents p).2]
  calc
    _ = ⨆ n : ℕ, weightSpace p.positiveGm (Gm.powerHom _ n) := by
      apply Submodule.ext
      intro X
      exact (dynamicLie k G p.positiveGm X.toMul).2.1
    _ = _ := by
      rw [← sup_iSup_nat_succ (fun n : ℕ => weightSpace p.positiveGm (Gm.powerHom _ n)),
        ← sup_iSup_nat_succ (fun n : ℕ => principalGrade p n)]
      simp only [Nat.cast_zero, Nat.cast_succ, hzero, positiveWeights_eq_positiveGrades p]

/-- The positive dynamic Borel realizes the pinned positive system, with the
contracted subgroup as its unipotent radical over the field and geometrically. -/
theorem principalBorelIdentification : PrincipalBorelIdentificationStatement.{u} := by
  intro k _ G _ p
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hP := principalBorel_represents p
  have hU := p.isRepresentedBy_positiveUnipotentHom
  have hclosed : IsClosedSubgroup (principalBorelHom p) :=
    Dynamic.Affine.isClosedSubgroup_parabolicHom _
  have hB : IsGeometricBorelSubgroup (principalBorelHom p) :=
    isGeometricBorel_of_regular_of_isSplitTorus p.isConnectedReductive p.isSplitTorus
      p.isMaximalTorus p.positiveCocharacter p.isGenericCocharacter_positiveCocharacter hclosed hP
  have ht : SubgroupFunctor.range p.inclusion ≤ Dynamic.parabolic p.positiveGm :=
    p.centralizer_positiveGm.ge.trans (Dynamic.centralizer_le_parabolic _)
  have hu := hU.2.le.trans (Dynamic.unipotent_le_parabolic p.positiveGm)
  let r := hP.factorHom p.positiveUnipotentHom hu
  have hr : r ≫ principalBorelHom p = p.positiveUnipotentHom := hP.factorHom_comp _ _
  have hrad : IsGeometricUnipotentRadical r :=
    dynamicGeometricUnipotentRadical k G p.isConnectedReductive p.positiveGm _ _
      (principalBorelHom p) r hP (by rw [hr]; exact hU)
  let : IsAffineHom (principalBorel p).X.hom := hclosed.isAffineHom
  have hvec : ∀ a : p.base.support, p.pinning.rootVector a ∈ principalUnipotentLie p := by
    intro a
    rw [principalUnipotentLie_eq_iSup]
    have hle : weightSpace p.inclusion (p.rootDatum.root a) ≤ principalGrade p 1 := by
      rw [principalGrade, ite_eq_right one_ne_zero]
      exact le_iSup₂_of_le a.val (p.base.height_one_of_mem_support a.property) le_rfl
    exact (le_iSup (fun n : ℕ => principalGrade p (n + 1)) 0) (hle (p.pinning.rootVector_mem a))
  exact ⟨hB, ⟨hB.1, p.isMaximalTorus, hP.factorHom p.inclusion ht, hP.factorHom_comp _ _⟩,
    ⟨r, hr, hrad.isUnipotentRadical, hrad⟩, principalBorelLie_eq_iSup p,
    principalUnipotentLie_eq_iSup p, hvec, (principalUnipotentLie p).sum_mem fun a _ => hvec a⟩

end Langlands.Ngo
