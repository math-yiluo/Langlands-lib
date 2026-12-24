import Langlands.Endoscopy.TransferFactor.CanonicalTitsProduct

/-! # Twists of a pinned Tits section -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor

universe u

private local instance {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) : Mono p.inclusion.hom.hom.left :=
  p.isMaximalTorus.2.1.mono

/-- The action on simple roots respects both the reflections and their pinned lifts.
The map on points may also represent a semilinear action. -/
structure TitsAction {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (f : rationalPoints G →* rationalPoints G) where
  simple : p.base.support ≃ p.base.support
  weyl : p.rootDatum.weylGroup ≃* p.rootDatum.weylGroup
  reflection : ∀ a, weyl (simpleReflection p a) = simpleReflection p (simple a)
  lift : ∀ a, f (p.titsNormalizerPoint a).val = (p.titsNormalizerPoint (simple a)).val
  torus : ∀ t, ∃ t', f (rationalPoints.map p.inclusion t) = rationalPoints.map p.inclusion t'

/-- A canonical section is equivariant and its representative of a fixed normalizer
coset is fixed. The acting Weyl element is detected on the whole character lattice. -/
def TitsActionStatement : Prop :=
  ∀ {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (n : p.rootDatum.weylGroup → normalizerPoints p.inclusion),
    IsCanonicalTitsSection p n →
    (∀ w, weylAction p.inclusion (n w) = w.val.weightEquiv) ∧
    (∀ u v t t', (n u).val * rationalPoints.map p.inclusion t =
      (n v).val * rationalPoints.map p.inclusion t' → u = v) ∧
    ((∀ a, IsSimpleTitsElement p a (p.titsNormalizerPoint a).val) →
      ∀ w, IsTitsElement p w (n w).val) ∧
    ∀ {f : rationalPoints G →* rationalPoints G} (b : TitsAction p f) w,
      f (n w).val = (n (b.weyl w)).val ∧
      ∀ t, f ((n w).val * rationalPoints.map p.inclusion t) =
        (n w).val * rationalPoints.map p.inclusion t → b.weyl w = w ∧ f (n w).val = (n w).val

end Langlands.Endoscopy.TwistedTransferFactor
