import Mathlib.GroupTheory.Coxeter.Basic
import Langlands.GroupScheme.Rational.TitsNormalizer

/-! # Braid relations for the pinned Tits lifts: statement

Source: `tits-1966-normalisateurs-de-tores-i`,
SHA-256 `8b05f6f9017c869388181f16c5598f2094d511ea9e46173c2a7b6f68fa6de96f`,
§§3.1–3.2 (printed pp. 107–108, PDF pp. 12–13), Theorem 3.3 (printed p. 108, PDF p. 13),
§4.2 (printed pp. 112–113, PDF pp. 17–18), Theorem 4.4 (printed p. 114, PDF p. 19) and
§4.6, relation (3) (printed p. 115, PDF p. 20).

The module states the proposition `TitsBraidStatement` and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SplitPinning

set_option autoImplicit false

variable {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G)

/-- The braid exponent `m(a, b)`: the order (Mathlib's `orderOf`, which is `0` for an element
of infinite order) of the product of the classes of the pinned lifts `n_a` and `n_b` in the
relative Weyl group `N_G(T)(k) / C_G(T)(k)`. -/
def titsBraidExponent (a b : p.base.support) : ℕ :=
  orderOf (p.titsWeylProjection (p.titsNormalizerGenerator a) *
    p.titsWeylProjection (p.titsNormalizerGenerator b))

/-- The product, from left to right, of the pinned lifts along Mathlib's alternating word
`alternatingWord a b m`, whose `m` letters alternate between `a` and `b` and end with `b`.
In Tits's notation this is `prod(m; n_a, n_b)`. -/
def titsAlternatingProduct (a b : p.base.support) (m : ℕ) : normalizerPoints p.inclusion :=
  ((CoxeterSystem.alternatingWord a b m).map p.titsNormalizerPoint).prod

end Langlands.GroupScheme.SplitPinning

namespace Langlands.GroupScheme

/-- **Braid relations for the pinned Tits lifts** (Tits 1966, Theorem 4.4 with §3.2 and
§4.6(3)). Let `p` be a split pinning of an affine group scheme `G` over a field `k`, with
pinned simple-reflection lifts `n_a` in `N_G(T)(k)`. For all simple roots `a, b` (including
`a = b`), the order `m(a, b)` of the product of the classes of `n_a` and `n_b` in the relative
Weyl group is positive, and the two alternating products of `n_a` and `n_b` with `m(a, b)`
factors, one ending with `n_b` and the other with `n_a`, are equal. -/
def TitsBraidStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (p : SplitPinning G) (a b : p.base.support),
    0 < p.titsBraidExponent a b ∧
      p.titsAlternatingProduct a b (p.titsBraidExponent a b) =
        p.titsAlternatingProduct b a (p.titsBraidExponent a b)

end Langlands.GroupScheme
