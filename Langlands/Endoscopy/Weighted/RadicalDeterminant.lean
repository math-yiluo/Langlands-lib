import Langlands.Endoscopy.Weighted.RadicalOpposition
import Langlands.Endoscopy.Weighted.LeviDescentActualProof
import Langlands.GroupScheme.Lie.WeightSpaceBracket

/-! # The determinant of `ad Z` on a dynamic radical and the discriminant ratio

Let `G` be a connected reductive group over a nonarchimedean local field `F`, `ν` a cocharacter
of `G`, `l : L → G` a representative of the centralizer `Z_G(ν)` and `𝔲` the Lie algebra of the
dynamic unipotent subgroup `U_G(ν)`. For a vector `z` of the Lie algebra of `L` whose image
`Z = l(z)` has a maximal torus as centralizer, `ad Z` restricted to `𝔲` is invertible and

`|det(ad Z|𝔲)|⁻¹ = |D_L(z)|^{1/2} / |D_G(Z)|^{1/2}`

(`ofReal_inv_det_eq`). The same holds for `ad Z'` with `Z' = l(m • z)`, `m ∈ L(F)`, with
the right side unchanged (`ofReal_inv_det_smul_eq`). These are the field-level forms of the
determinant factor computed for the generic Levi of an integral model in
`Langlands.Endoscopy.Weighted.ParahoricRadicalProof`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8000

namespace RadicalDeterminant
open LeviLatticeActual LeviDescentActual

/-- Conjugating by a Lie automorphism preserving a submodule does not change the determinant
of the restricted adjoint operator. -/
theorem det_restrict_conj {k V : Type*} [Field k] [LieRing V] [LieAlgebra k V]
    (n : Submodule k V) (Z : V) (E : V ≃ₗ⁅k⁆ V) (he : n.map E.toLinearEquiv.toLinearMap = n)
    (hn : ∀ x ∈ n, LieAlgebra.ad k V Z x ∈ n)
    (Z' : V) (hZ' : E Z = Z') (hn' : ∀ x ∈ n, LieAlgebra.ad k V Z' x ∈ n) :
    LinearMap.det ((LieAlgebra.ad k V Z').restrict hn') =
      LinearMap.det ((LieAlgebra.ad k V Z).restrict hn) := by
  subst Z'
  let e := (E.toLinearEquiv.submoduleMap n).trans (LinearEquiv.ofEq _ _ he)
  have h : (LieAlgebra.ad k V (E Z)).restrict hn' =
      e.toLinearMap ∘ₗ (LieAlgebra.ad k V Z).restrict hn ∘ₗ e.symm.toLinearMap := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact Subtype.ext (E.map_lie Z x).symm
  rw [h, LinearMap.det_conj]

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [IsAffine G.X.left] in
/-- A vector of weight zero preserves the sum of the positive weight spaces. -/
theorem ad_mem_positiveWeights (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    {Z : Additive (lieKernel G F)} (hZ : Z ∈ weightSpace ν 0) :
    ∀ x ∈ positiveWeights ν, LieAlgebra.ad F _ Z x ∈ positiveWeights ν := by
  intro x hx
  refine Submodule.iSup_induction _ (motive := fun x => LieAlgebra.ad F _ Z x ∈ positiveWeights ν) hx
    (fun n y hy => ?_) (by simp) (fun a b ha hb => ?_)
  · have h := Lie.lie_mem_weightSpace_add ν hZ hy
    rw [zero_add] at h
    exact Submodule.mem_iSup_of_mem n h
  · rw [map_add]
    exact add_mem ha hb

omit [IsAffine G.X.left] in
/-- A vector of weight zero preserves the sum of the negative weight spaces. -/
theorem ad_mem_negativeWeights (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    {Z : Additive (lieKernel G F)} (hZ : Z ∈ weightSpace ν 0) :
    ∀ x ∈ negativeWeights ν, LieAlgebra.ad F _ Z x ∈ negativeWeights ν := by
  intro x hx
  refine Submodule.iSup_induction _ (motive := fun x => LieAlgebra.ad F _ Z x ∈ negativeWeights ν) hx
    (fun n y hy => ?_) (by simp) (fun a b ha hb => ?_)
  · have h := Lie.lie_mem_weightSpace_add ν hZ hy
    rw [zero_add] at h
    exact Submodule.mem_iSup_of_mem n h
  · rw [map_add]
    exact add_mem ha hb

omit [IsAffine G.X.left] in
/-- The Lie algebra of a representative of the centralizer `Z_G(ν)` maps onto the weight-zero
space of `ν`. -/
theorem range_eq_weightSpace_zero (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom L.X.hom] (l : L ⟶ G)
    (hl : (Dynamic.centralizer ν).IsRepresentedBy l) :
    LinearMap.range (Lie.targetMapLinear l F) = weightSpace ν 0 := by
  rw [← SubgroupFunctor.lie_eq_range _ F l hl]
  have h : ∀ X : Additive (lieKernel G F), X ∈ (Dynamic.centralizer ν).lie F ↔
      X ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of F)) 0) :=
    fun X => (dynamicLie F G ν X.toMul).1
  rw [Gm.powerHom_apply, zero_smul] at h
  ext X
  exact h X

/-- Conjugation by a rational point of a representative of `Z_G(ν)` preserves the Lie algebra
of `U_G(ν)`. -/
theorem map_conjugation_radical (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
    {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom L.X.hom] (l : L ⟶ G)
    (hl : (Dynamic.centralizer ν).IsRepresentedBy l) (m : rationalPoints L) :
    (LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F)).map
      (RationalLie.conjugation G (rationalPoints.map l m)).toLinearEquiv.toLinearMap =
        LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F) := by
  let g := rationalPoints.map l m
  have hmem : g ∈ (torusCentralizer ν).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer, ← hl.2]
    exact SubgroupFunctor.mem_range.mpr ⟨m, rfl⟩
  have hnorm : IsNormalizingPoint ν g (Iso.refl _) :=
    isNormalizingPoint_refl_iff.mpr ((mem_torusCentralizer_base_iff ν g).mp hmem)
  have hcoeff : AffineWeil.sectionsCoeffEquiv F G g = G.constantPoint g _ := by
    change (ringTestSelfIso F).hom ≫ g = _
    unfold constantPoint
    congr 1
    apply Over.OverMorphism.ext
    change 𝟙 _ = Spec.map (𝟙 (CommRingCat.of F))
    simp
  have he : (RationalLie.conjugation G g).toLinearEquiv.toLinearMap = basePointAdjoint g := by
    change adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) = _
    rw [hcoeff]
  rw [he, range_unipotentHom, positiveWeights, Submodule.map_iSup]
  refine iSup_congr fun n => ?_
  simpa only [Iso.refl_inv, Category.id_comp] using
    hnorm.map_weightSpace (Gm.powerHom (Spec (CommRingCat.of F)) ((n : ℤ) + 1))

/-- The image of a vector of the Lie algebra of a representative of `Z_G(ν)` preserves the Lie
algebra of `U_G(ν)`. -/
theorem ad_mem_radical (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
    {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom L.X.hom] (l : L ⟶ G)
    (hl : (Dynamic.centralizer ν).IsRepresentedBy l) (z : RationalLie.Space L) :
    ∀ x ∈ LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F),
      LieAlgebra.ad F _ (Lie.targetMapLinear l F z) x ∈
        LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F) := by
  rw [range_unipotentHom]
  refine ad_mem_positiveWeights ν ?_
  rw [← range_eq_weightSpace_zero ν l hl]
  exact LinearMap.mem_range_self _ z

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **The radical determinant factor.** Let `l : L → G` represent the centralizer `Z_G(ν)` in a
connected reductive group `G`, and let `z` be a vector of the Lie algebra of `L` whose image
`Z = l(z)` has a maximal torus as its centralizer. Then `ad Z` restricted to the Lie algebra
`𝔲` of `U_G(ν)` has nonzero determinant, and the inverse of its normalized absolute value is
the ratio of the discriminant factors of `z` in `L` and of `Z` in `G`. -/
theorem ofReal_inv_det_eq (hG : IsConnectedReductive G)
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
    {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom L.X.hom] (l : L ⟶ G)
    (hl : (Dynamic.centralizer ν).IsRepresentedBy l) (z : RationalLie.Space L)
    (ht : ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j ∧
        (Lie.elementCentralizer G (Lie.targetMapLinear l F z).toMul).IsRepresentedBy j) :
    ∀ hn : ∀ x ∈ LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F),
        LieAlgebra.ad F _ (Lie.targetMapLinear l F z) x ∈
          LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F),
      LinearMap.det ((LieAlgebra.ad F _ (Lie.targetMapLinear l F z)).restrict hn) ≠ 0 ∧
        ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue F
            (LinearMap.det ((LieAlgebra.ad F _ (Lie.targetMapLinear l F z)).restrict hn)))⁻¹ =
          ENNReal.ofReal (lieDiscriminantFactor F z /
            lieDiscriminantFactor F (Lie.targetMapLinear l F z)) := by
  rw [range_unipotentHom]
  intro hn
  obtain ⟨T, j, hj, hr⟩ := ht
  have : Mono l.hom.hom := hl.1
  have he : Function.Injective (Lie.targetMapLieHom l F) := Lie.targetMapLinear_injective l F
  have heq : LinearMap.range (Lie.targetMapLieHom l F).toLinearMap = weightSpace ν 0 :=
    range_eq_weightSpace_zero ν l hl
  have hz : Lie.targetMapLieHom l F z ∈ weightSpace ν 0 := by
    rw [← heq]
    exact LinearMap.mem_range_self _ z
  have hm := ad_mem_negativeWeights ν hz
  obtain ⟨hker, hd, hdual⟩ := RadicalOpposition.centralizer_det ν j hG hj _ hz hr hn hm
  have hc : IsCompl (LinearMap.range (Lie.targetMapLieHom l F).toLinearMap)
      (positiveWeights ν ⊔ negativeWeights ν) := by
    have h := isCompl_zero_sup ν
    rw [Gm.powerHom_apply, zero_smul] at h
    rw [heq]
    exact h
  rw [← heq] at hker
  have hf := RadicalOpposition.factor (Lie.targetMapLieHom l F) _ _ he hc
    (disjoint_positive_negative ν) z hker hn hm hdual
  rw [hf.1] at hd
  have hz' := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1).1
  have hpos : 0 < lieDiscriminantFactor F z := Real.sqrt_pos.mpr (AbsoluteValue.pos _ hz')
  refine ⟨fun h0 => (mul_ne_zero_iff.mp hd).2 ?_, ofReal_inv_eq_ratio hpos.ne' hf.2⟩
  exact (pow_eq_zero_iff two_ne_zero).mpr h0

/-- **The radical determinant factor after conjugation in the Levi.** In the situation of
`ofReal_inv_det_eq`, the same conclusion holds for `ad Z'` with `Z' = l(m • z)` for every
rational point `m` of `L`, with the same discriminant ratio of `z`. -/
theorem ofReal_inv_det_smul_eq (hG : IsConnectedReductive G)
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
    {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom L.X.hom] (l : L ⟶ G)
    (hl : (Dynamic.centralizer ν).IsRepresentedBy l) (z : RationalLie.Space L)
    (ht : ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j ∧
        (Lie.elementCentralizer G (Lie.targetMapLinear l F z).toMul).IsRepresentedBy j)
    (m : rationalPoints L) :
    ∀ hu : ∀ x ∈ LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F),
        LieAlgebra.ad F _ (Lie.targetMapLinear l F (m • z)) x ∈
          LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F),
      LinearMap.det ((LieAlgebra.ad F _ (Lie.targetMapLinear l F (m • z))).restrict hu) ≠ 0 ∧
        ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue F
            (LinearMap.det ((LieAlgebra.ad F _ (Lie.targetMapLinear l F (m • z))).restrict hu)))⁻¹ =
          ENNReal.ofReal (lieDiscriminantFactor F z /
            lieDiscriminantFactor F (Lie.targetMapLinear l F z)) := by
  intro hu
  have hn := ad_mem_radical ν l hl z
  have he : LinearMap.det ((LieAlgebra.ad F _ (Lie.targetMapLinear l F (m • z))).restrict hu) =
      LinearMap.det ((LieAlgebra.ad F _ (Lie.targetMapLinear l F z)).restrict hn) :=
    det_restrict_conj
    (LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F))
    (Lie.targetMapLieHom l F z) (RationalLie.conjugation G (rationalPoints.map l m))
    (map_conjugation_radical ν l hl m) hn (Lie.targetMapLieHom l F (m • z))
    (smul_targetMapLieHom l m z) hu
  rw [he]
  exact ofReal_inv_det_eq hG ν l hl z ht hn

end RadicalDeterminant
end Langlands.Endoscopy.Weighted
