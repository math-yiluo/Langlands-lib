# Intermediate parameters in the same packet table

`MiddleParametersStatement` gives the intermediate keys needed for the
transitivity argument of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets*, §6.2, pp. 104–105.
It is a construction on the standard parameters of `Classification`,
using `MiddleKeys` from `ChartCuts`.

Assume `B.Presents` at every key of a packet table. The extra conditions
on this table are grouped in `PacketCoordinates.CatalogConditions`.

* At each group index the traces of its catalog blocks are linearly
  independent as complex functions of the Arthur source element.
* For each $d$, increasing the standard degree by $2d$ within the family
  preserves the block traces in the same source coordinates. `enlarge`
  keeps the discriminant or quadratic extension unchanged.
* A block fixed by the catalog involution is conjugate self-dual for the
  family action, which is untwisted outside the unitary family.
* The good-type predicate agrees at keys of the same family whose
  standard degrees have equal parity.

Then for any group defining the range of the induction and any in-range
presentation with at least two GL blocks there is a key in this table of
the same family as the original key. Its block multiset is the residual
multiset plus two copies of the ordered GL list with the last entry
omitted. Its good-type predicate agrees with those of both endpoints.
These are exactly the requirements of `MiddleKeys`. This result does
not assert the catalog conditions for an arbitrary packet table.
