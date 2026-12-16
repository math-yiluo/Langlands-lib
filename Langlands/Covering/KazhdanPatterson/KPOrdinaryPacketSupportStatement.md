# Cuspidal and noncuspidal ordinary fibres

`KPOrdinaryPacketSupportStatement` concerns the canonical linear rank-two
quotient over a number field with compact additive adelic quotient. Start
with a set $A$ of irreducible subrepresentations. For those spherical outside
a finite set $V$, choose pairs giving the outside Hecke action. Keep the
indices $s$ matching a prescribed family in trace and determinant everywhere
outside $V$. Suppose an isobaric datum $D$ gives the Euler polynomials of a
member of $s$ almost everywhere, as in `KPHasIsobaricParameters`.

The statement gives the following alternatives.

* There is a rank-two cuspidal realization $S$ whose class gives $D$ as a
  singleton. Each member of $s$ is the closure of $S$ in the canonical
  space. For every bounded linear operator on this space the sum of
  `kpDiscreteTraceWeight` over $s$ is its weight on that closure.
* No member of $s$ lies in the cuspidal subspace. The datum $D$ is the
  multiset of two rank-one cuspidal classes, possibly equal. This case
  imposes no bound on the number of summands in the fibre.

This internal statement refines the grouping in `KPOrdinaryFibreStatement`
for pairs arising from `KPOrdinaryDiscreteExpansionStatement`. Its inputs
are motivated by the separation of cuspidal blocks in `other_blocks` and
the total rank identity in `GeneralLinearResidualHeckeCharacterStatement`.
The weight equality concerns the defined compression traces and does not
assert trace class for arbitrary bounded operators.
