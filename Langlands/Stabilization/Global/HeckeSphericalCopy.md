# The spherical action on a realized discrete copy

Arthur, *The Endoscopic Classification of Representations*, §3.5, p. 161,
uses the unit off the displayed places in (3.5.9).
`HeckeSphericalCopyStatement` is a derived link between that product
setting and the selection of actual ordinary isotypic parts in
`HeckeDiscrete`.

Fix a radius $t$, a map $q$ on global Hecke classes and a value $c$.
Assume `D.Covers q t c`, which includes coverage of every isotypic part
in this fibre having outside invariants at an admissible level by the
joint labels in the corresponding level fibre. Take such a global part
$p$ and a `TestAction` realizing its chosen irreducible copy in the sense
of `HeckeDiscrete.Realizes`. The action preserves the inner product.

Let $S$ contain all infinite places, with finite part containing the
required bad places. Use product data whose finite levels agree with the
Hecke stage off $S$. Then `D.Visible` at the finite part of $S$, defined
using the isotypic part in the canonical Hilbert space, is equivalent to
existence of a nonzero vector of the realization fixed by `outsideUnits`.
If visible, the part belongs to a joint label in the level fibre of
$(t,c)$, and the full realized action has that label's spherical character
for `unitSubgroup` in the away kernel. In particular the character acts
on every fixed vector of the copy by the specified double coset sums.

The criterion uses equality of the two descriptions of the outside
subgroup, invariance of selection under change of irreducible copy, and
the isometric intertwiner from `Realizes`. It assumes the coverage property
and makes no choice of local tensor factors.
