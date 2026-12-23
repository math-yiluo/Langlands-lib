import Langlands.GroupScheme.Rational.TitsNormalizer

/-! # Normalizer cosets of the torus of a split pinning -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

private local instance {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) : Mono p.inclusion.hom.hom.left :=
  p.isMaximalTorus.2.1.mono

/-- Over an infinite field, a point acting by an automorphism on the rational
points of the pinned torus lies in a unique Weyl coset of that torus. -/
def PinnedNormalizerCosetsStatement : Prop :=
  ∀ (K : Type u) [Field K] [Infinite K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] (p : SplitPinning G)
    (n : p.rootDatum.weylGroup → normalizerPoints p.inclusion),
    (∀ w, weylAction p.inclusion (n w) = w.val.weightEquiv) →
    (∀ (g : rationalPoints G) (τ : p.torus ≅ p.torus),
      (∀ t : rationalPoints p.torus.toGrp,
        g * rationalPoints.map p.inclusion t * g⁻¹ =
          rationalPoints.map p.inclusion (rationalPoints.map (CommGroupScheme.groupHom τ.hom) t)) →
      ∃ (w : p.rootDatum.weylGroup) (t : rationalPoints p.torus.toGrp),
        g = (n w).val * rationalPoints.map p.inclusion t) ∧
    ∀ (u v : p.rootDatum.weylGroup) (t t' : rationalPoints p.torus.toGrp),
      (n u).val * rationalPoints.map p.inclusion t =
        (n v).val * rationalPoints.map p.inclusion t' → u = v

end Langlands.Endoscopy.TransferFactor
