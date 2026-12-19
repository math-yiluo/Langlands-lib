import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.OppositeIntersection
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Mathlib.Algebra.Lie.TraceForm

/-! # The Killing form pairs opposite unipotent Lie algebras -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u

/-- Let `G` be connected reductive over a field `F` of characteristic zero, `ν` a cocharacter
of `G` and `μ = ν⁻¹` the opposite cocharacter. Write `𝔲` and `𝔲̄` for the images in
`𝔤 = Lie(G)` of the Lie algebras of `U_G(ν)` and `U_G(μ)` under the differentials of their
inclusions. Then the Killing form of `𝔤` pairs `𝔲` and `𝔲̄` perfectly: an element of `𝔲`
orthogonal to `𝔲̄` is zero, and an element of `𝔲̄` orthogonal to `𝔲` is zero. -/
def LeviKillingPairingStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom],
    GroupScheme.IsConnectedReductive G →
    ∀ (ν μ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ G),
    μ = GroupScheme.Dynamic.oppositeCocharacter ν →
    ∀ [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme ν).X.hom]
      [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme μ).X.hom],
    (∀ a ∈ LinearMap.range (GroupScheme.Lie.targetMapLinear
        (GroupScheme.Dynamic.Affine.unipotentHom ν) F),
      (∀ b ∈ LinearMap.range (GroupScheme.Lie.targetMapLinear
          (GroupScheme.Dynamic.Affine.unipotentHom μ) F),
        killingForm F (RationalLie.Space G) a b = 0) → a = 0) ∧
    (∀ b ∈ LinearMap.range (GroupScheme.Lie.targetMapLinear
        (GroupScheme.Dynamic.Affine.unipotentHom μ) F),
      (∀ a ∈ LinearMap.range (GroupScheme.Lie.targetMapLinear
          (GroupScheme.Dynamic.Affine.unipotentHom ν) F),
        killingForm F (RationalLie.Space G) a b = 0) → b = 0)

end Langlands.Endoscopy.Weighted
