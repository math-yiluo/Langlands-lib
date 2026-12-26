# Finiteness of a nonnegative character expansion

This module states `SelectedFinitenessStatement`. It says that a nonnegative,
locally finite sum of irreducible characters has only finitely many terms if
it agrees with a finite linear combination of irreducible characters. The
setting is a group of local points `LocalGroup` whose specified open subgroup
`LocalGroup.identity` is the whole group.

## Statement

Let `L : LocalGroup` satisfy `∀ x : L.X, x ∈ L.identity`. Then
`L.IdentityTest` consists of all Schwartz–Bruhat functions on `L.X`. Suppose
we are given:

- an index type `ι` with labels `label : ι → L.Irr` (admissible irreducible
  isomorphism classes) and real weights `w : ι → ℝ` with `0 ≤ w s` for all
  `s`;
- local finiteness `hfin`: for every test `f`, the set of `s` with
  `w s * θ_{label s}(f) ≠ 0` is finite;
- finitely many labels `ρ : Fin m → L.Irr` with complex coefficients
  `c : Fin m → ℂ` such that, for every test `f`,
  $$\sum_{s} w_s\,\theta_{\mathrm{label}(s)}(f) = \sum_{k} c_k\,\theta_{\rho(k)}(f).$$

On the left, `f` determines the finite set of nonzero terms, and the sum runs
over that set, `(hfin f).toFinset`. Here `θ = LocalGroup.theta` is the actual
distribution character with respect to the Haar measure `L.haar`. The
conclusion is that `{s | w s ≠ 0}` is finite.

## Mathematical content

At a fixed compact open subgroup `K`, the characters of the inequivalent
irreducible admissible representations with nonzero `K`-fixed vectors are
linearly independent on the bi-`K`-invariant Hecke algebra (Bernstein and
Zelevinsky, *Representations of the group GL(n,F) where F is a local
non-archimedean field*, Russian Math. Surveys 31:3 (1976), Proposition 2.19,
which the Library proves as
`Langlands.Character.finiteFamilyLinearIndependence`). The character of the
normalized indicator of `K` is the dimension of the `K`-fixed vectors, which
is nonnegative. So at level `K` the left side is a combination of finitely
many labels, and each label's coefficient is a sum of nonnegative weights.
Comparing coefficients puts every label of positive weight in the range of
`ρ`. For a fixed label, the members of positive weight are all nonzero terms
at the indicator of a level where the label has fixed vectors, and there are
only finitely many of those.

## Use in the global comparison

In Arthur, *The Endoscopic Classification of Representations*, §7.4, identity
(7.4.16), printed p. 424, the left side is a nonnegative sum of unitary
characters at the distinguished place. Its terms come from the discrete
automorphic summands with fixed components away from that place. For each
test only finitely many of these summands contribute. This statement turns
such a locally finite expansion into a finite one when the other side is
already known to be a finite combination of characters. For example, the
normalized packet distribution `PacketTable.arthurTrace` is such a
combination.

The hypothesis that `L.identity` is the whole group excludes the even
orthogonal case. There, identity-component tests do not separate a
representation from its twist by the sign character of the component group,
and this statement makes no claim.
