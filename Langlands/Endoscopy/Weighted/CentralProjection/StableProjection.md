# Central projection for a positive argument

`StableProjectionStatement` is a restricted form of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.7, pp. 157–158.
It spells out the induction in the last sentence of the proof for
the trivial Levi datum. The application is the pair of equalities
following (21) on p. 172.

Let \(D\) be the initial ambient based datum with finite action
preserving its base. Fix the Levi roots \(M\). Use the actual dual
torus and its restriction to the initial coroot lattice, with the
induced action on that lattice. `ProjectionFamily` takes the
integral models, geometric data, measures and Iwasawa data of
[ModelComparison](ModelComparison.md) at all pairs of nodes reached
from the full set of roots. This is a comparison for data with these
identifications. Constructing the models or the descent diagram from
an arbitrary reductive group is outside the assertion.

In particular all nodes on a side have the same character lattice
and the same toral input \(x\). A proper parameter can remove roots
while retaining the torus. Its coordinates are read after geometric
conjugation at each node, without any integrality constraint on the
conjugator. The covering side keeps the cocharacter
lattice of the initial simply connected cover even if the coroots
of the surviving subsystem span a smaller lattice.

Suppose the residue characteristic \(p\) is prime, the character
rank plus one is less than \(p\), and every character evaluation on
the argument belongs to the maximal ideal of the splitting field.
`NodeComparison` asserts that the central and covering components
are positive and agree with the components at the initial node.
It gives the translated unit identity and equality of the two
weighted Lie class sums at every reached node.

`StableComparison` uses [ParameterTower](ParameterTower.md).
At \(R\) the lifts are the classes of the fixed Levi center modulo
the fixed ambient center \(Z_R\). The child \(S\) consists of the
roots surviving on the parameter. The stable value is defined by
\[
  s_R=r_R-\sum_{\substack{q\ne 1\\q\ \mathrm{elliptic}}}
            [Z_{S(q)}:Z_R]^{-1}s_{S(q)} .
\]
The assertion gives finiteness and a matching of the proper
parameters preserving child sets and these indices, with multiplier
one. It gives equality of the two stable values at the full root
set, using `originalValue` and `coverValue` (zero away from the
reached nodes). More generally any extensions of the class sums off
the reached nodes give the same comparison at every reached node.
