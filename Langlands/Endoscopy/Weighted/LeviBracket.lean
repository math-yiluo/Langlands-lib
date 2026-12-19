import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.OppositeIntersection
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality

/-! # The Levi Lie algebra normalizes the opposite unipotent Lie algebras -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u

/-- Let `G` be connected reductive over a field `F`, `ν` a cocharacter of `G` and
`μ = ν⁻¹` the opposite cocharacter. Write `e : 𝔩 → 𝔤` for the differential of the inclusion
of the Levi `Z_G(ν)`, and `𝔲`, `𝔲̄` for the images in `𝔤` of the Lie algebras of `U_G(ν)` and
`U_G(μ)` under the differentials of their inclusions. Then for every `z ∈ 𝔩` the operator
`ad (e z)` maps `𝔲` into `𝔲` and `𝔲̄` into `𝔲̄`. -/
def LeviBracketStatement : Prop :=
  ∀ {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom],
    GroupScheme.IsConnectedReductive G →
    ∀ (ν μ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ G),
    μ = GroupScheme.Dynamic.oppositeCocharacter ν →
    ∀ [IsAffineHom (GroupScheme.Dynamic.Affine.centralizerScheme ν).X.hom]
      [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme ν).X.hom]
      [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme μ).X.hom]
      (z : RationalLie.Space (GroupScheme.Dynamic.Affine.centralizerScheme ν)),
    (∀ N ∈ LinearMap.range (GroupScheme.Lie.targetMapLinear
        (GroupScheme.Dynamic.Affine.unipotentHom ν) F),
      LieAlgebra.ad F (RationalLie.Space G) (GroupScheme.Lie.targetMapLieHom
          (GroupScheme.Dynamic.Affine.centralizerHom ν) F z) N ∈
        LinearMap.range (GroupScheme.Lie.targetMapLinear
          (GroupScheme.Dynamic.Affine.unipotentHom ν) F)) ∧
    (∀ N ∈ LinearMap.range (GroupScheme.Lie.targetMapLinear
        (GroupScheme.Dynamic.Affine.unipotentHom μ) F),
      LieAlgebra.ad F (RationalLie.Space G) (GroupScheme.Lie.targetMapLieHom
          (GroupScheme.Dynamic.Affine.centralizerHom ν) F z) N ∈
        LinearMap.range (GroupScheme.Lie.targetMapLinear
          (GroupScheme.Dynamic.Affine.unipotentHom μ) F))

end Langlands.Endoscopy.Weighted
