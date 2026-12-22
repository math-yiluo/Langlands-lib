# Uniqueness of the centralizer identifications of a nonstandard triple

Module `Langlands.Endoscopy.Nonstandard.TripleIdentification` states that the
identification of rational Lie centralizers used by
`Langlands.Endoscopy.Nonstandard.LeviTriple.MatchedMeasures` is unique at regular
toral points.

## Background

Let `T : LeviTriple A B` be a nonstandard triple over a field `F`, with geometric
field `K` of characteristic zero. Let `X` be a toral point of `A` over `K`, let
`Y` be a rational Lie vector of `A`, and let `Z` be one of `B`. The predicate
`LeviTriple.IdentifiesCentralizers X Y Z e` (module
`Langlands.Endoscopy.Nonstandard.TripleTransfer`) concerns an `F`-linear
isomorphism

$$e : \mathfrak g_A^{Y} \xrightarrow{\ \sim\ } \mathfrak g_B^{Z}$$

of rational Lie centralizers (`centralizerLie`). It asks for `K`-points `g` of
`A.group` and `h` of `B.group` such that:

- `g` conjugates `Y` to the torus vector of `X` and `h` conjugates `Z` to the
  torus vector of `T.lieMap X` (`AtTorus`);
- for every `V` in the centralizer of `Y`, the same `g` carries `V` to the torus
  vector of some toral point `U`, and the same `h` carries `e V` to the torus
  vector of `T.lieMap U`.

In Waldspurger, *L'endoscopie tordue n'est pas si tordue, intégrales orbitales*
(manuscript, 2006), §3.10, p. 39, the centralizer measures of corresponding
regular elements are compared through this kind of identification of their
centralizers, which are tori. `LeviTriple.MatchedMeasures` asks, for each pair
of points of two stable families, only that some such `e` exists and carries one
centralizer measure to the other. The statement below shows that at a regular
point there is at most one candidate `e`.

## The statement

`IdentifiesCentralizersUniqueStatement` says: if `X` is regular
(`ToralRegular X`, no root vanishes at `X`) and both `e` and `e'` satisfy
`T.IdentifiesCentralizers X Y Z`, then `e = e'`. The hypotheses are exactly
those of the predicate, with `ToralRegular X` added.

Mathematically, two conjugators of `Y` to the same regular torus vector differ
by an element of the centralizer of that vector. For a regular vector this
centralizer is the maximal torus, and the torus fixes every torus vector. So the
toral point `U` attached to a direction `V` does not depend on the conjugator.
The same argument on the side of `B`, at the regular point `T.lieMap X`, shows
that the toral point `T.lieMap U` determines `e V`.

## Declarations

- `IdentifiesCentralizersUniqueStatement`: the uniqueness statement above. This
  module states it and does not prove it.
