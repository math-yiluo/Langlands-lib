import Langlands.Group.RootBaseCoxeter
import Langlands.GroupScheme.Rational.TitsNormalizer

/-! # Pinning on a simple root transported by a Tits representative -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open GroupScheme Langlands.Group.RootBase

universe u

/-- When a Weyl element takes one simple root to another, the product of the pinned
    representatives along any reduced word transports the normalized additive maps exactly. -/
def LeviPinnedConjugationStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (p : SplitPinning G) (l : List p.base.support) (a c : p.base.support),
    l.length = len p.base (l.map (simple p.base)).prod →
    p.rootDatum.weylGroupToPerm (l.map (simple p.base)).prod a = c →
    (p.normalizedSimpleRootParametrizations a).hom ≫
      (G.innerIso (l.map p.titsNormalizerPoint).prod.val).hom =
        (p.normalizedSimpleRootParametrizations c).hom

end Langlands.Endoscopy.Cover
