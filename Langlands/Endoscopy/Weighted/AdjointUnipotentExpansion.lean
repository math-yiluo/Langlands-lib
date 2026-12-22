import Langlands.Endoscopy.Weighted.GradedNilpotentRaising
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-!
# The adjoint action of a dynamic unipotent subgroup to first order

Let `ι : H ⟶ G` be a homomorphism of affine groups over a field `k`, with `H` smooth and `G`
locally of finite type, and let `χ` be a cocharacter of `H`. Write `𝔤(w)` for the weight spaces
of `χ ≫ ι` in `Lie(G)` and `𝔤(≥ n)` for their sum over `w ≥ n`. This file states that:

* a rational point `u` of `U_H(χ)` satisfies `Ad(ι u) Y ≡ Y` modulo `𝔤(≥ w + 1)` for
  `Y ∈ 𝔤(w)`;
* every vector `z` of `χ`-weight `j ≥ 1` in `Lie(H)` is the leading term of a rational point `u`
  of `U_H(χ)`, in the sense that `Ad(ι u) Y ≡ Y + ⁅dι z, Y⁆` modulo `𝔤(≥ w + j + 1)` for
  `Y ∈ 𝔤(w)`.

The file states the proposition and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- **The adjoint action of `U_H(χ)(k)` to first order.**

Let `k` be a field, `H` a smooth affine group over `k`, `G` an affine group locally of finite type
over `k`, `ι : H ⟶ G` a homomorphism and `χ : 𝔾_m ⟶ H` a cocharacter. The adjoint action of a
rational point `g` of `G` on `Lie(G)(k)` is `g • Y` (`RationalLie.rationalAdjoint`). Then:

1. for every rational point `u` of `Dynamic.unipotent χ`, every integer `w` and every `Y` of
   `χ ≫ ι`-weight `w`, the vector `Ad(ι u) Y - Y` lies in `weightAtLeast (χ ≫ ι) (w + 1)`;
2. for every integer `j ≥ 1` and every `z` of `χ`-weight `j` in `Lie(H)(k)` there is a rational
   point `u` of `Dynamic.unipotent χ` such that, for every integer `w` and every `Y` of
   `χ ≫ ι`-weight `w`, the vector `Ad(ι u) Y - Y - ⁅dι z, Y⁆` lies in
   `weightAtLeast (χ ≫ ι) (w + j + 1)`, where `dι = Lie.targetMapLinear ι k`. -/
def AdjointUnipotentExpansionStatement : Prop :=
  ∀ (k : Type u) [Field k] (H G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom H.X.hom] [Smooth H.X.hom] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (ι : H ⟶ G) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H),
    (∀ u ∈ (Dynamic.unipotent χ).rationalPoints, ∀ w : ℤ,
      ∀ Y ∈ weightSpace (χ ≫ ι) (Gm.powerHom (Spec (CommRingCat.of k)) w),
        rationalPoints.map ι u • Y - Y ∈ weightAtLeast (χ ≫ ι) (w + 1)) ∧
    ∀ j : ℤ, 1 ≤ j → ∀ z ∈ weightSpace χ (Gm.powerHom (Spec (CommRingCat.of k)) j),
      ∃ u ∈ (Dynamic.unipotent χ).rationalPoints, ∀ w : ℤ,
        ∀ Y ∈ weightSpace (χ ≫ ι) (Gm.powerHom (Spec (CommRingCat.of k)) w),
          rationalPoints.map ι u • Y - Y - ⁅Lie.targetMapLinear ι k z, Y⁆ ∈
            weightAtLeast (χ ≫ ι) (w + j + 1)

end Langlands.Endoscopy.Weighted.GradedNilpotent
