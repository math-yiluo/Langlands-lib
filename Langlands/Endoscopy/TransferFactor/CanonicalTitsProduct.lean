import Langlands.Endoscopy.TransferFactor.TitsSection
import Langlands.GroupScheme.Rational.TitsNormalizer

/-! # The canonical Tits section and its product law -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- The section is given by every reduced expression in the pinned lifts.
Its multiplicative defect is the product of coroot signs from LS Lemma 2.1.A. -/
def IsCanonicalTitsSection {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)
    (n : p.rootDatum.weylGroup → normalizerPoints p.inclusion) : Prop :=
  (∀ w : p.rootDatum.weylGroup, ∃ l : List p.base.support,
    (l.map (simpleReflection p)).prod = w ∧
    (∀ l' : List p.base.support, (l'.map (simpleReflection p)).prod = w →
      l.length ≤ l'.length)) ∧
  (∀ l : List p.base.support,
    (∀ l' : List p.base.support, (l'.map (simpleReflection p)).prod =
        (l.map (simpleReflection p)).prod → l.length ≤ l'.length) →
      n (l.map (simpleReflection p)).prod = (l.map p.titsNormalizerPoint).prod) ∧
  ∀ u v : p.rootDatum.weylGroup,
    (n u).val * (n v).val = rationalPoints.map p.inclusion
      (∏ᶠ (j : p.rootIndex) (_ : p.base.IsPos j ∧
          ¬ p.base.IsPos ((u⁻¹).val.indexEquiv j) ∧
          p.base.IsPos (((u * v)⁻¹).val.indexEquiv j)),
        rationalPoints.map (CommGroupScheme.groupHom (p.rootDatum.coroot j))
          ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm (-1))) *
      (n (u * v)).val

/-- Existence and product law of the pinned section over a field. -/
def CanonicalTitsProductStatement : Prop :=
  ∀ (K : Type u) [Field K] (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    (p : SplitPinning G), ∃ n : p.rootDatum.weylGroup → normalizerPoints p.inclusion,
      IsCanonicalTitsSection p n

end Langlands.Endoscopy.TransferFactor
