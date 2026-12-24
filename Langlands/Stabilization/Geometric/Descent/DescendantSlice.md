# The Jordan slice on the inherited central torus

In the ordinary descent formulas of Arthur, *A stable trace formula II.
Global descent formulas*, §1, pp. 11–13 and §2, pp. 14–16, the central
character on the inverse image of the neutral centralizer is inherited
from the original group. `GlobalDescendant.character` uses the identity
map of the original torus. The construction of the descendant torus
retains the local models and identifying isomorphisms, so the adelic
character and each product of its local restrictions agree with the
original ones. In particular unitarity is equivalent on the two sides.

Let $S$ contain the archimedean places and let $p$ be a bounded
representative of a rational class over the semisimple label.
`p.descendantSlice hS E` constructs the Jordan slice from a global
descendant model $E$ at $p$. It uses the localized subgroup of $E$ at
each place and the embedding of the original torus in $E$. The embedding
composes to the original one, so `jordanSlice` supplies its compatibility
with localization and the height condition. The resulting slice has the
rational lift specified by $p$.

`InvariantSliceData` lists the additional inputs for one invariant term.
They comprise the test space, distribution basis, coefficient families,
conjugation compatibility and ordinary germ transport with its basis
condition. `InvariantSliceData.term` applies `invariantTerm` with the
constructed slice. The resulting term has the original rational point
in the same component, so it represents the specified fibre. The
construction assumes the indicated model and distribution data.
