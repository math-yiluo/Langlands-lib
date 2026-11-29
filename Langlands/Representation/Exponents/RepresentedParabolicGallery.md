# Facet galleries for a finite family of integral functionals

This module proves a combinatorial lemma used for the implication (i) ⇒ (iii) of the
Theorem of Renard 2026, VI.5.4 (printed pp.173–175 / PDF pp.179–181). It replaces Renard's factorization of Weyl
elements into elementary ones (Bernstein–Zelevinsky 1977, Lemma 2.17) by a gallery
argument in the cocharacter lattice of the split component of the Levi. It uses only
Mathlib and makes no group-theoretic or representation-theoretic claim.

## Setting

`X` is an additive commutative group and `F : Finset (X →+ ℤ)` a finite set of additive
maps to `ℤ`. In the application `X` is the cocharacter lattice of the split component `A`
of a Levi `M` and `F` consists of the nonzero restrictions to `A` of the relative roots of
a maximal split torus containing `A`.

- `IsRegular F x`: no member of `F` vanishes at `x`.
- `SamePattern F x y`: for every `f ∈ F`, `0 < f x ↔ 0 < f y`.
- `IsFacetStep F x y μ`: every `f ∈ F` positive at `x` or at `y` is nonnegative at `μ`;
  some member of `F` vanishes at `μ`; any two members `f, g` vanishing at `μ` are
  proportional, `f x • g = g x • f`; and for each member vanishing at `μ`, positivity at
  `x` is equivalent to negativity at `y`.
- `GalleryStep F x y`: `x` and `y` are regular and either have the same sign pattern or
  are related by a facet step through some `μ`.

For regular `x` and `y`, a facet step with `F` closed under negation puts `μ` in the
closures of both sign chambers. The endpoints have opposite signs exactly on the
members vanishing at `μ`.

## Main result

`reflTransGen_galleryStep F x y hx hy`: for regular `x` and `y` there is a finite chain
from `x` to `y` (`Relation.ReflTransGen (GalleryStep F) x y`).

## Proof

1. *Perturbation* (`exists_forall_ne_zero`, `exists_bound`). For every pair `f, g ∈ F` with
   `f x • g ≠ g x • f` the functional `f x • g − g x • f` is nonzero. Finitely many nonzero
   functionals have a common non-zero point `δ`: by induction on the set, if `h₀ δ₀ = 0`
   choose `z` with `h₀ z ≠ 0` and replace `δ₀` by `N • δ₀ + z` for a large `N`. Put
   `y' = N • y + δ` for `N` larger than all `|f δ|` and `|h δ|`. Then `y'` is regular, has
   the sign pattern of `y` (`pos_iff_of_abs_lt`), and the pair `(x, y')` is generic
   (`IsGenericPair`): if `f x * g y' = g x * f y'` then `f x • g = g x • f`.
2. *First wall* (`exists_facetStep`). If `x` and `y'` disagree on some member of `F`,
   choose `f₀` in the disagreement set minimizing the crossing time
   `|f x| / (|f x| + |f y'|)` (Mathlib's `Finset.exists_min_image`, in `ℚ`). Put
   `μ = |f₀ y'| • x + |f₀ x| • y'` and `y₁ = K • μ + y'` with `K` larger than all
   `|f y'|`. Minimality, rewritten without division, gives `0 ≤ f μ` when `f x > 0`
   and `f μ ≤ 0` when `f x < 0`; `f₀ μ = 0`; on the members vanishing at `μ` the
   genericity of `(x, y')` gives proportionality, and `x`, `y₁` have opposite signs; away
   from them `y₁` has the sign of `μ`. Genericity passes to `(y₁, y')` since
   `y₁ = (K a) • x + (K b + 1) • y'` with `K a > 0`, and proportionality at one regular
   point transfers to every point (`smul_eq_smul_of_smul_eq_smul`). The disagreement set
   of `(y₁, y')` is a proper subset of that of `(x, y')`: `f₀` leaves it.
3. *Induction* (`reflTransGen_of_isGenericPair`): strong induction on the cardinality of
   the disagreement set; when it is empty, `x` and `y'` have the same pattern. A final
   same-pattern step joins `y'` to `y`.

## The sign pattern of a parabolic in the wall

`samePattern_or_of_isFacetStep hneg hx hy hz hstep hzμ` is used to find the parabolics of
the Levi of a wall. Assume that `F` is closed under negation (`hneg`), that `x`, `y`, `z`
are regular, that `IsFacetStep F x y μ` holds, and that every `g ∈ F` with `0 ≤ g z`
has `0 ≤ g μ`. Then `z` has the sign pattern of `x` or of `y`.

Proof. Let `f₀ ∈ F` vanish at `μ`.

- Off the wall (`g μ ≠ 0`), `z`, `x` and `y` all have the sign of `g μ`. If, say,
  `g μ > 0` and `g w < 0` for one of the three regular points `w`, then `-g` is positive
  at `w`, so by the hypotheses `-g μ ≥ 0`, a contradiction. The case `g μ < 0` follows
  by applying this to `-g`.
- On the wall (`g μ = 0`), proportionality `f₀ x • g = g x • f₀` gives
  `g x · f₀ z = f₀ x · g z`. With the arithmetic lemma `mul_pos_iff_of_ne` (for nonzero
  integers, `0 < a b ↔ (0 < a ↔ 0 < b)`), the relation `0 < g z ↔ 0 < g x` is equivalent
  to `0 < f₀ z ↔ 0 < f₀ x`.
- If `f₀` has the same sign at `z` and `x`, then `z` has the pattern of `x`. Otherwise,
  the opposite signs of each wall functional at `x` and `y` (`IsFacetStep.opposite`)
  give the pattern of `y`.
