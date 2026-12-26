# Finiteness of a nonnegative character expansion on identity-component tests

This module states `IdentityFinitenessStatement`. It says that a nonnegative,
locally finite sum of irreducible characters has only finitely many terms if,
on tests supported in the identity component, it agrees with a finite linear
combination of irreducible characters. The setting is a group of local points
`LocalGroup` whose specified open subgroup `LocalGroup.identity` has index one
or two. Index two is the even orthogonal case, where `L.X` is the full
orthogonal group and `L.identity` its special orthogonal subgroup.

## Statement

Let `L : LocalGroup` with `L.identity.toSubgroup.index = 1` or `= 2`. The
tests are `L.IdentityTest`, the Schwartz–Bruhat functions on `L.X` vanishing
off `L.identity`. Suppose we are given:

- an index type `ι` with labels `label : ι → L.Irr` (admissible irreducible
  isomorphism classes of representations of the full group `L.X`) and real
  weights `w : ι → ℝ` with `0 ≤ w s` for all `s`;
- local finiteness `hfin`: for every identity-component test `f`, the set of
  `s` with `w s * θ_{label s}(f) ≠ 0` is finite;
- finitely many labels `ρ : Fin m → L.Irr` with complex coefficients
  `c : Fin m → ℂ` such that, for every identity-component test `f`,
  $$\sum_{s} w_s\,\theta_{\mathrm{label}(s)}(f) = \sum_{k} c_k\,\theta_{\rho(k)}(f).$$

On the left, `f` determines the finite set of nonzero terms, and the sum runs
over that set, `(hfin f).toFinset`. Here `θ = LocalGroup.theta` is the actual
distribution character of the full group with respect to the Haar measure
`L.haar`, evaluated on tests supported in the identity component. The
conclusion is that `{s | w s ≠ 0}` is finite.

## Mathematical content

At index two the identity-component tests do not separate a representation
`π` of the full group from its twist `π ⊗ χ` by the sign character `χ`
trivial exactly on `L.identity`. They do determine the sum of the two
characters: for every Schwartz–Bruhat function `f` on `L.X`, the function
`f + χ f` vanishes off `L.identity`, and
$$\theta_\pi(f + \chi f) = \theta_\pi(f) + \theta_{\pi\otimes\chi}(f).$$
The hypothesis therefore gives an identity of characters of the full group
for the doubled families `{π_s, π_s ⊗ χ}` and `{ρ_k, ρ_k ⊗ χ}`. The doubled
family still has nonnegative weights.

At a fixed compact open subgroup `K`, the characters of inequivalent
irreducible admissible representations with nonzero `K`-fixed vectors are
linearly independent on the bi-`K`-invariant Hecke algebra (Bernstein and
Zelevinsky, *Representations of the group GL(n,F) where F is a local
non-archimedean field*, Russian Math. Surveys 31:3 (1976), Proposition 2.19,
which the Library proves as
`Langlands.Character.finiteFamilyLinearIndependence`). The character of the
normalized indicator of `K` is the dimension of the `K`-fixed vectors, which
is nonnegative. Comparing coefficients therefore puts every label of positive
weight among the `ρ k` and their twists, a finite set. For a fixed label, the
members of positive weight are nonzero terms at the identity-component test
built from the indicator of a level where the label has fixed vectors, and
there are only finitely many of those. At index one, `χ` is trivial and the
same argument applies.

## Use in the global comparison

In Arthur, *The Endoscopic Classification of Representations*, §7.4, identity
(7.4.16), printed p. 424, the left side is a nonnegative sum of unitary
characters at the distinguished place. Its terms come from the discrete
automorphic summands with fixed components away from that place. For each
test only finitely many of these summands contribute. This statement turns
such a locally finite expansion into a finite one when the other side is
already a finite combination of characters, for example the normalized packet
distribution `PacketTable.arthurTrace`. It applies to the convention of the
Library's packet tables for even orthogonal groups: representations of the
full orthogonal group, tested on functions supported in the special orthogonal
group (Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, §1.6, pp. 21–23).
