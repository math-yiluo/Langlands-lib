# Cocharacters of the split center and relative transport

Use the coordinate bases in [TitsMatrix](TitsMatrix.md). This module states
an integral assertion for the sum of the returning coroots. Its data are a
`Levi` for each of the three groups of the path and two actions on the
absolute torus. It works before any evaluation in a field.

## Levi data

A `Levi` records a level $H\in\mathbb Z^n$, a signed permutation $\gamma$ for
the action of a Galois generator and a component bit. `Standard` asks that
$H$ be dominant, that $\gamma$ preserve the positive coroots and that it fix
$H$. No order condition on $\gamma$ is needed for the lattice statement.
In the split examples $\gamma=1$. In nonsplit even orthogonal coordinates
it changes the last sign. In unitary coordinates it is negative reversal.

The roots of the centralizer of $H$ are those with pairing zero. In these
bases each root is a positive rational multiple of its coroot when the two
lattices are identified by their coordinate bases. In particular the
positive Levi coroots `pos` are exactly the positive coroots orthogonal to
$H$ for the ordinary dot product. Thus `splitCenter` is

$$X=\{x\in\mathbb Z^n:\gamma x=x,\quad r\cdot x=0
  \text{ for each positive Levi coroot }r\}.$$

Indeed annihilating the Levi roots is precisely the condition for a
cocharacter of its diagonal torus to factor through the center. Galois
fixedness means it is defined over the base field. The inclusion of $X$
into the ambient lattice is `L.splitCenter.subtype`. Equal positive levels
force constant coordinates on each GL block. Negative reversal requires
opposite values on the mirror blocks in the unitary case. In type D a
single remaining zero coordinate is unconstrained by the Levi roots,
so a split binary special orthogonal factor retains its cocharacter.
The nonsplit involution forces that coordinate to vanish.

## Weyl actions

`L.Relative M w` requires a valid ambient action intertwining the Galois
actions and carrying the positive Levi coroots onto the target positive
Levi coroots. This is the Borel-pair condition on $w_T$. It allows both
components in type D. Restriction to the special orthogonal group requires
even flip parity in addition.

`extended` records adjoining the component to a Levi as in AGIKMS §1.2.
`FullRelative` further requires equal component bits and, when set,
preservation of the last hyperbolic pair. The latter expresses that the
middle swap must still act on the distinguished pair. In particular when
the last pair gives a split binary torus, exchanging it with a GL block of
width one can preserve the connected Levi and move the extra reflection.
The comparison of this coordinate test with conjugation of groups of points
is separate from the lattice statement.

## The sum

`CentralLatticeStatement` says that for three standard data and composable
relative actions $a,b$, the product is relative, each positive coroot $r$
with $ar<0$ and $bar>0$ is outside the source Levi, and

$$\sum_{r>0,\ ar<0,\ bar>0}r\in X.$$

The last assertion is integral. Centrality of a value at $-1$ by itself
would only test parities. One way to see the origin of the stronger
assertion is to reflect the set of summands by a source Levi reflection.
The reflection and its two transports preserve the signs of roots outside
the respective Levis, so the sum is fixed. Galois permutes the same set.
The component bit plays no part in this assertion.

## Sources

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.2 pp. 16–17, §1.7 pp. 23–24, A.3 pp. 140–142 and A.6 p. 153. The level
and fixed lattice description gives a coordinate formulation of the
split-center assertion on p. 153.
