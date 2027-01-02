# Mixed packet pairings from pinned factor comparisons

In [AGIKMS](https://arxiv.org/abs/2410.13504v3), the proof of Lemma 7.6.2
uses Corollary 4.5.3 on the smaller mixed parameter and the change of
pairings from Lemma 4.4.4(2). The following is an internal reduction for
that step. It lets one prescribe the product of two signs at each
component without having to specify both signs in advance.

## Local inputs

Fix a row context `R`, transfers `D` for a packet table `B`, and operator
models `models`. Write $J$ for `B.duality models`. The predicate
`MixedPinnedFactors.Input R D models a b β` has two constructors.

* `original` uses [the original alternatives](MixedAllFactors.md),
  including identity duality at degree zero.
* `pinned` uses one pair of GL rows of scalar $β$ on common charts, a
  [pinned realization](MixedCoordinateChange.md) and its
  [ordinary cuts and matrix rays](MixedPinnedPrincipal.md). The same
  models give the induction at the source. Require ECR1 at both keys and
  the projected matching condition at the source.

The `Negative` predicate also accepts a co-tempered negative factor
with the specified scalar. The same row context and operator models
serve all labels, but the lists of blocks, the charts and the pinned
pairs can vary.

`Lemmas` collects the standard cut, conjugation, matrix ray and source
geometry implications together with the projected factor and
[comparison over all labels](MixedImageFactors.md) implications.
`Input.image` uses `MatrixData.input` and `terminalSquare` in the pinned
case. No identification of the coordinates of a different key change
is needed.

## Simultaneous comparison and multiplicities

Assume `Lemmas` and `MixedAllFactors.Conditions D J y x move`. At each
component $s$ of the source $y$, supply a pair of admissible scalars with
positive and negative inputs at the corresponding sides of $s$ and
$\mathrm{move}(s)$. In `comparison` admissibility can be any relation
on the two scalars depending on $s$. Choose them jointly, convert the
inputs to projected factor inputs and apply `MixedImageFactorsStatement`
with `mixedComparison` and `transportMatching`. Substitution of the
resulting scalar equalities transfers admissibility to the factors
of the single comparison $T$. Its component map is `move`, its duality
agrees with $J$ by heterogeneous equality and its sign equals that of
$J$. Both factors retain the signed cut identity for any change of keys
at their scalar, subject to ECR1 at the target key.

For `pairings`, take the relation $βδ=ρ(s)$. Suppose also that both
packets are paired, the target $x$ is independent and ECR2 holds at $x$.
Then `T.beta = ρ` by the definition of the product. Applying
[`mixedPairing`](MixedPairingProof.md) gives equality of the multiplicity
of every source irreducible and that of its image. For an occurrence $j$
whose label $π$ has multiplicity one, and an occurrence $k$ of its image,
the two identities become

$$
ρ(0)\,\mathrm{sign}_x(k,s_x)
 = \mathrm{sign}_y(j,s_y) J.\mathrm{sign}(π),\qquad
\frac{\mathrm{sign}_x(k,\mathrm{move}(s))}{\mathrm{sign}_y(j,s)}
 = \frac{ρ(0)}{ρ(s)},
$$

where $s_y,s_x$ are the Arthur elements. The proof substitutes the
product, component map and sign equalities in the pairing identities.
It leaves the construction of the common data and the local comparisons,
including the matrix rays, as hypotheses.
