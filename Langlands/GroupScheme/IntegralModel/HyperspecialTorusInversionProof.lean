import Langlands.GroupScheme.IntegralModel.HyperspecialTorusInversionStatement
import Langlands.GroupScheme.IntegralModel.HyperspecialGaloisPinningProof
import Langlands.GroupScheme.IntegralModel.IntegralPointDescent
import Langlands.GroupScheme.Reductive.GaloisPinnedTorusInversionProof
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-!
# An automorphism preserving a hyperspecial subgroup and inverting a split torus

The compatible integral pinnings give a torus-inverting automorphism over a finite Galois
extension. Descend it to the ground field and use reflection of integral-point membership
under scalar extension to verify that its continuous point map preserves the hyperspecial
subgroup.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme.IntegralModel

/-- The hyperspecial subgroup is preserved by a continuous automorphism of `G(F)` that
inverts the rational points of a maximal split torus of the model. -/
theorem hyperspecialTorusInversion : HyperspecialTorusInversionStatement.{u} := by
  intro F _ _ _ _ G hG M hM
  obtain ⟨S, jS, hsplit, hclosed, hspecial, hgeneric, T, j, s, hs, E, A,
    _, _, _, _, _, _, _, _, _, _, _, _, hint, p, eT, Y, ψ, hp, hgp, hgY, hψT, hψv, ⟨e⟩⟩ :=
    hyperspecialGaloisPinning F G hG M hM
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨φ, hφE, hφT⟩ := galoisPinnedTorusInversion F E G T j p eT Y ψ hp hgp hgY hψT hψv
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let θ : rationalPoints G ≃ₜ* rationalPoints G :=
    { rationalPoints.mapEquiv φ with
      continuous_toFun := continuous_rationalPointMap F φ.hom.hom.hom
      continuous_invFun := continuous_rationalPointMap F φ.inv.hom.hom }
  refine ⟨S, jS, hsplit, hclosed, hspecial, hgeneric, θ, ?_, ?_⟩
  · ext g
    change rationalPoints.map φ.hom g ∈ M.integralPoints ↔ g ∈ M.integralPoints
    rw [← M.mem_integralPoints_rationalExtend_iff A E hint (rationalPoints.map φ.hom g),
      ← M.mem_integralPoints_rationalExtend_iff A E hint g, rationalExtend_map]
    change rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F E)).map φ.hom)
        (rationalExtend F E G g) ∈ _ ↔ _
    rw [hφE]
    simpa only [e.map_integralPoints] using
      (Subgroup.mem_map_iff_mem (f := rationalPoints.map ψ.hom)
        (K := (M.baseChange A E).integralPoints) (x := rationalExtend F E G g)
        (rationalPoints.mapEquiv ψ).injective)
  · intro t
    change rationalPoints.map φ.hom (rationalPoints.map (M.genericTorusMap S jS) t) = _
    rw [← hs]
    change t ≫ (CommGroupScheme.groupHom s ≫ j ≫ φ.hom).hom.hom =
      (t ≫ (CommGroupScheme.groupHom s ≫ j).hom.hom)⁻¹
    rw [hφT]
    simp only [Grp.comp_hom_hom, ← Category.assoc]
    rw [comp_groupHom_neg_one (C := T), GrpObj.inv_comp]

end Langlands.GroupScheme.IntegralModel
