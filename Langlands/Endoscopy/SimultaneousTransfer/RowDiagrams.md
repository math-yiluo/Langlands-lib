# Common matching diagrams on a regular row

`HasRowDiagrams` asks for a geometric datum with the [torus correspondence](../TransferFactor/ToralRelativeStatements.md) and a system of terms realizing the root products. Transport preserves the datum, so every target class uses the same correspondence.

The inversion in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.4.9, pp. 91–92 compares terms at rational classes in one
geometric class. Here is a way to arrange cancellation of the root terms in
that comparison. It uses the [geometric evaluation of the restricted root
product](../TwistedTransferFactor/GeometricTerms.md).

## Transport of a diagram

Work over a field of characteristic zero with fixed norm and auxiliary data.
`NormData.SameTarget p q` says that the targets of two matching pairs become
geometrically conjugate after auxiliary projection. By changing the target
conjugator in the match at $p$, one gets a match of the same source with the
projected target at $q$. [Norm uniqueness](NormClass.md) now gives geometric
conjugacy of the two sources.

Take a diagram at $p$. Write $x,y$ for its source and target conjugators and
$u,v$ for conjugators from the two points at $p$ to the corresponding points
at $q$. The convention is $d\mapsto u^{-1}d\alpha(u)$ on the source.
`SameTarget.transport` uses $xu,yv$ and the original pinned torus parameter.
On the source side compose the identification of the neutral component with
the restriction of the [canonical centralizer isomorphism](CentralizerTransport.md).
Over the algebraic closure this restriction is induced by
$\operatorname{Int}(u^{-1})$. Composing with $\operatorname{Int}(xu)$
therefore gives precisely the original square with $\operatorname{Int}(x)$.
The torus, its map into the pinned torus and all the root data stay fixed.
Consequently `SameTarget.realizes` preserves each of the four conditions
relating the diagram to a geometric datum.

## Cancellation

Over a nonarchimedean local field of characteristic zero, start with
`X : M.Terms`. For each pair choose a reference pair from its `SameTarget`
class. Equal classes give equal choices by extensionality of the defining
predicates. `NormData.rowDiagrams X` transports the reference diagram and
uses its χ-data. It retains the original splitting terms and pairing cycles.
For pairs $p,q$ with `SameTarget p q`, `rowDiagrams_roots` gives equality of
the full root products, including their indexing data. In particular
`rowDiagrams_relative` computes the relative factor of these terms as
`(X.cycles p q).deltaImp`.

`LocalMatching.HasRowDiagrams` requires the root products in a given matching
to be obtained this way. Two pairs on one row have the same auxiliary point,
so the relative root term is $1$ by `LocalFamily.RowAt.roots_one`. When both
rows have such diagrams, `changesBy_iff` reduces [change of rows](CycleVariation.md)
to `DualChange.Relates` on the pairing cycles at each rational class. This
calculation does not establish that replacing the root products in arbitrary
normalized factors preserves their normalization, nor does it supply the
maps and boundary relations between the cycles.
