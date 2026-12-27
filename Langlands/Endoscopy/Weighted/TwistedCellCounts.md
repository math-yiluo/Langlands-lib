# Twisted counts on chamber cells

This is the finite summation step between a description of twisted points
by local orbits and the Fourier equations of `TwistedClassMass`. The inputs
include the description of the isomorphism classes, their residual masses
and the trace formula for each twist.

For a finite groupoid, `PointFibres` records a bijection of a dependent sum
of indices with its skeleton, via a family of representatives. The mass of
a fibre is the sum of reciprocal automorphism orders of its representatives.
The unit weight case of `GroupoidCardinality.weightedCard_eq_sum` and the
sum over a sigma type give `card_eq_sum`.

Fix a chamber table $A$, a face $Q$, a discrete subgroup $\Gamma$ of the
relative space and a parameter $\xi$. For a twist $l$ in a finite abelian
group $S$, `Index` consists of triples $(c,j,\gamma)$ where

* the class invariant satisfies $i(c)=-l$,
* $j$ is a cell of $c$,
* $\gamma\in\Gamma$ and $\gamma+\xi$ lies in the face body at the cell sample.

Compactness of the convex hull of finitely many vertices makes the last
index finite. `sum_residual` sums the mass
$\chi(-i(c)) b q^r A.\mathrm{mass}(c,j)$ over the triples. The inverse
character removes the character in the density. With integral base heights,
the sum over translates inserts exactly the hit count in
`ChamberCells.truncatedFace`. Summing over cells and then over classes
therefore gives the sum of `truncatedMass` over the classes with $i(c)=-l$.

`TwistedPoints.spectrum` assumes character traces whose evaluation at each
$l$ is the cardinality of a groupoid with these fibres and masses. Applying
the two sum identities gives `ClassSpectrum` at the chosen character. This
argument leaves the geometric point parametrization, fibre mass calculation
and trace formula as separate inputs.
