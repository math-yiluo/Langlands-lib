import Langlands.Endoscopy.Weighted.GradeWeightStability
import Langlands.Endoscopy.Weighted.GradedAssociatedCocharacter
import Langlands.Endoscopy.Weighted.TriangularOrbitProof
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Rational.ParabolicCocharacterConjugacy
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof

/-! # Rational conjugation of the graded raising criterion -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.Endoscopy.Weighted.RationalLie
  Langlands.GroupScheme.Lie.FieldLie

universe u

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

open RationalLie

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

private theorem inner_smul (g : rationalPoints G) (v : Space G) :
    Lie.targetMapLinear (G.innerIso g).hom k v = g • v := by
  rw [Lie.targetMapLinear_innerIso]
  change adjoint G k _ v = adjoint G k (AffineWeil.sectionsCoeffEquiv k G g) v
  congr 2
  change G.constantPoint g _ = (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso k).hom ≫ g
  unfold constantPoint
  congr 1
  apply Over.OverMorphism.ext
  have h := (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso k).hom.w
  simpa using h.symm

private theorem smul_weight (g : rationalPoints G)
    {χ ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    (e : χ ≫ (G.innerIso g).hom = ν) (i : ℤ)
    {v : Space G} (hv : v ∈ weightSpace χ (Gm.powerHom _ i)) :
    g • v ∈ weightSpace ν (Gm.powerHom _ i) := by
  rw [← e, ← inner_smul]
  exact lieKernelHomLinear_mem_weightSpace (G.innerIso g).hom χ _ hv

private theorem inv_smul_weightAtLeast (g : rationalPoints G)
    {χ ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    (e : χ ≫ (G.innerIso g).hom = ν) (n : ℤ)
    {v : Space G} (hv : v ∈ weightAtLeast ν n) :
    g⁻¹ • v ∈ weightAtLeast χ n := by
  have he : ν ≫ (G.innerIso g).inv = χ := by rw [← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hi : Lie.targetMapLinear (G.innerIso g).inv k v = g⁻¹ • v := by
    rw [← inv_smul_eq_iff, inv_inv, ← inner_smul, Lie.targetMapLinear_inv_hom]
  rw [← hi]
  have le : (weightAtLeast ν n).map (Lie.targetMapLinear (G.innerIso g).inv k) ≤
      weightAtLeast χ n := by
    unfold weightAtLeast
    rw [Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hn => ?_
    refine le_iSup₂_of_le i hn ?_
    rintro _ ⟨x, hx, rfl⟩
    have h := lieKernelHomLinear_mem_weightSpace (G.innerIso g).inv ν _ hx
    rwa [he] at h
  exact le ⟨v, hv, rfl⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
/-- From the graded associated cocharacter, first raise in its own coordinates
and then transport to a prescribed maximal split torus. -/
theorem raising_of_associated (h : GradedAssociatedCocharacterStatement.{u}) :
    GradedNilpotentRaisingStatement.{u} := by
  intro k _ _ G _ hG N hp hr m _ hm a C _ _ j hj hc S s hs r X hX hnil
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨χ, hx, hdiff⟩ := h k G hG N hp hr m hm a C j hj hc r X hX hnil
  have orbit := triangularOrbit_of_graded (identityComponentι C ≫ j) χ (grade a r) X hX hx
    (grade_stable a j hj r) (grade_graded a j hj r χ) hdiff
  obtain ⟨g, ξ, hμ⟩ :=
    exists_innerIso_comp_eq_cocharacter smoothMaximalSplitTorusConjugacy hs χ
  let incl := identityComponentι C ≫ j
  let t := rationalPoints.map incl g
  have he : (χ ≫ incl) ≫ (G.innerIso t).hom = CommGroupScheme.groupHom ξ ≫ s ≫ incl := by
    unfold t
    rw [rationalPoints.map_apply, Category.assoc, comp_innerIso_hom_comp, ← Category.assoc,
      hμ, Category.assoc]
  refine ⟨g, CommGroupScheme.groupHom ξ, smul_weight t he 2 hx, ?_⟩
  intro Z hZ
  have hZ' : t⁻¹ • Z ∈ grade a r := by
    unfold t
    rw [← map_inv]
    exact grade_stable a j hj r _ Z hZ.1
  obtain ⟨u, _, hu⟩ := orbit _ ⟨hZ', inv_smul_weightAtLeast t he 3 hZ.2⟩
  refine ⟨g * u * g⁻¹, ?_⟩
  change rationalPoints.map incl _ • (t • X) = t • X + Z
  rw [map_mul, map_mul, map_inv, mul_smul, mul_smul]
  change t • (rationalPoints.map incl u • (t⁻¹ • (t • X))) = _
  rw [inv_smul_smul, hu]
  rw [← inner_smul t, map_add, inner_smul, inner_smul, smul_inv_smul]

end Langlands.Endoscopy.Weighted.GradedNilpotent
