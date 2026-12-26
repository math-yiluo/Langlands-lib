# Discrete realization by locally finite families at positive degree

This module states `PositiveLocallyDiscreteStatement`. Take a fibre `F` at a
key `x` whose group has positive standard degree. If `F` is locally discrete
(`Fibre.LocallyDiscrete`, module
`Langlands.Endoscopy.Classification.LocallyDiscrete`) and satisfies the late
identity `Fibre.Extracted` (module
`Langlands.Endoscopy.Classification.LateComparison`), then `F` is discrete
(`Fibre.Discrete`).

## Sources

- J. Arthur, *The Endoscopic Classification of Representations: Orthogonal
  and Symplectic Groups*, AMS Colloquium Publications 61, 2013, §7.4:
  identity (7.4.16) and Proposition 7.4.3, printed p. 424.
- C. P. Mok, *Endoscopic classification of representations of quasi-split
  unitary groups*, arXiv:1206.0882v5, §8.4, identity (8.4.10).

## The statement

`PositiveLocallyDiscreteStatement` takes a fibre `F : D.Fibre x` and assumes:

- `0 < x.G.degree`;
- `F.LocallyDiscrete`: for each selected auxiliary character `ξ : F.dual`, the
  main coefficient `F.R.main f (F.R.chosen ξ)` has an expansion as a locally
  finite sum, with nonnegative weights, of characters of discrete terms;
- `F.Extracted`: the selected Fourier coefficients, and the equality of
  `∑ ξ, F.R.main f (F.R.chosen ξ)` with
  `Late.orbitCount * B.arthurTrace x f` for every identity test `f`.

It concludes `F.Discrete`: each of these expansions can be taken over a finite
index `Fin n` that does not depend on the test.

## Relation to `LocallyDiscreteStatement`

`LocallyDiscreteStatement` reaches the same conclusion under the hypothesis
that every point of `(B.group x).X` lies in the identity subgroup
`(B.group x).identity`. That hypothesis excludes the even orthogonal groups.
This statement replaces it by positive degree. At every group of positive
standard degree, the packet table (field `PacketTable.components`) identifies
the index of the identity subgroup with `ECR.Kind.index` of the group's kind.
That index is 2 for the even orthogonal kind and 1 for every other kind. So
the statement covers every kind, including the even orthogonal one.

## Mathematical content

Combine the families over all `ξ ∈ F.dual` into one family indexed by pairs
`(ξ, s)`. Because `F.dual` is finite, this family is still locally finite. By
`Fibre.Extracted`, its character sum on identity tests equals
`Late.orbitCount` times the normalized packet distribution
`PacketTable.arthurTrace`. That distribution is a finite linear combination of
the characters of the packet's labels.

At index 1 or 2, a locally finite character expansion with nonnegative
weights that agrees with a finite combination of characters on identity
tests has only finitely many terms of nonzero weight. This is
`IdentityFinitenessStatement` (module
`Langlands.Endoscopy.Classification.IdentityFiniteness`). At index 2,
identity tests do not separate a representation from its twist by the sign
character trivial exactly on the identity subgroup. They do determine the sum
of the two characters, which gives an identity of characters of the full
group for the doubled families, still with nonnegative weights. Linear
independence of characters then bounds the labels of positive weight. Hence
for each `ξ` only finitely many terms have nonzero weight, and enumerating
them gives the finite expansion that `Fibre.Discrete` requires.

Arthur draws the same conclusion in the other direction. From (7.4.16) he
deduces that the right side is a finite sum of characters (Proposition
7.4.3). Here the late identity supplies the finite right side, and the
finiteness of the left side follows.

## Scope

The statement uses `Fibre.Extracted`, so it applies once the late identity
for the fibre is available. It does not apply at the stage of
`Fibre.Earlier` alone. In the reduction of `LocalSystem.EarlierInput`, the
late identity at a global-case key comes from `LateComparisonStatement`
(module `Langlands.Endoscopy.Classification.LateComparison`) applied to
`Fibre.Earlier` and the local `ECR2` relation at the same key.
