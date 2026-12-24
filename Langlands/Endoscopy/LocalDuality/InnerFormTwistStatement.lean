import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteStatement
import Langlands.GroupScheme.GaloisPointRational

/-! # The inner form defined by a cocycle modulo the centre -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Existence of the inner form of `G` defined by `c` (Serre, *Galois cohomology*, III.1.3 and
I.5.3, twisting). Let `F` be a field with separable closure `K`, `G` an affine group scheme
locally of finite type over `F`, `z : Z → G` central and `c : Gal(K/F) → G(K)` locally constant
with `c(στ)⁻¹ c(σ) σ(c(τ))` in the image of `Z(K)`. Then there are an affine group scheme `H`
locally of finite type over `F` and an isomorphism `e : H_K ≅ G_K` of group schemes over `K` whose
map on `K`-points carries the Galois action `σ • h` on `H(K)` to `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹`. -/
def InnerFormTwistStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G Z : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (z : Z ⟶ G), IsCentral z →
    ∀ c : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K), IsLocallyConstant c →
      (∀ σ τ : K ≃ₐ[F] K, ∃ x : Z.affinePoints (CommAlgCat.of F K),
        Z.affinePointsTarget z (CommAlgCat.of F K) x = (c (σ * τ))⁻¹ * (c σ * σ • c τ)) →
      ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.X.hom)
        (_ : LocallyOfFiniteType H.X.hom)
        (e : GaloisPointComparison.baseChanged F K H ≅ GaloisPointComparison.baseChanged F K G),
        ∀ (σ : K ≃ₐ[F] K) (h : H.affinePoints (CommAlgCat.of F K)),
          GaloisPointComparison.baseChangeCoeffEquiv F K G (rationalPoints.map e.hom
            ((GaloisPointComparison.baseChangeCoeffEquiv F K H).symm (σ • h))) =
            c σ * σ • GaloisPointComparison.baseChangeCoeffEquiv F K G (rationalPoints.map e.hom
            ((GaloisPointComparison.baseChangeCoeffEquiv F K H).symm (h))) * (c σ)⁻¹

end Langlands.Endoscopy.LocalDuality
