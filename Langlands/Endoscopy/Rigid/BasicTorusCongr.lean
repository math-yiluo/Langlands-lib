import Langlands.Endoscopy.Rigid.BasicTorusMap

/-! # Independence of representatives for the map on basic torus classes -/

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Postcomposition by a morphism of commutative group schemes preserves equality
of basic classes with the identity as central inclusion. -/
theorem mapBasicTorus_eq_of_eq {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
    {S S' : CommGroupScheme (Spec (CommRingCat.of F))} (E : DExtension F K) (f : S ⟶ S')
    {z z' : {z // IsBasicCocycle E (𝟙 S.toGrp) z}}
    (h : BasicH1.mk E _ z = BasicH1.mk E _ z') :
    BasicH1.mk E _ (mapBasicTorus E f z) = BasicH1.mk E _ (mapBasicTorus E f z') := by
  obtain ⟨a, ha⟩ := Quotient.exact h
  let p := affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
  refine Quotient.sound ⟨p a, fun w => ?_⟩
  change p (z'.val.val w) = (p a)⁻¹ * p (z.val.val w) * E.proj w • p a
  rw [ha, map_mul, map_mul, map_inv]
  exact congrArg (_ * ·) (affinePointsTarget_smul (CommGroupScheme.groupHom f) (E.proj w) a)

end Langlands.Endoscopy.Rigid
