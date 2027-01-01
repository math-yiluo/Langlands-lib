# Weyl transport before adjustment

In the refinement of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.5.1, pp. 812–814, one uses torus
representatives before adjusting to a positive system. For a torus
expansion `K` the equation `K.compatible` only compares stable classes.
`DescentGeometry.RawAlignment K t` makes the stronger comparison of the
**raw pairs** at `t` by giving an endoscopic change whose map `onPair`
is `K.raw t`. The following statement formulates a construction and a
criterion for this stronger property. It is an internal consequence of
the coordinate formulas of `StableParameters` and `DescentRefinement`.
This file gives the definitions and statement, without a proof of the
statement.

## A change in the ambient Weyl coordinates

`original E j` uses the change of VII.1.7(1), pp. 763–764, supplied by
`E.P.norm` at a family index and the identity change at the additional
quasi-split inner term. At a Weyl element $w$, `Transport E j w` calls
for the torus map followed by $w$, the Weyl embedding conjugated by $w$,
and the shift $c$ replaced by
\[
  c'(\sigma) = w c(\sigma) \sigma(w^{-1}).
\]
It includes the endoscopic condition and agreement on stable classes
with `E.norm j`. `Moved w` gives the corresponding formula for a pair,
using the same transformation of its Weyl cocycle and the action of $w$
on its parameter. This is the Weyl part of the equivalence in VII.1.1,
pp. 749–750, with the centralizer factor set to one. Chamber adjustment
as in `DescentMarking.Adjusts` comes after this operation.

## Scope of `DescentRawTransportStatement`

The only additional hypothesis on the expansion is `ContinuousWeyl E.C`,
local constancy of the ambient Galois action on each Weyl element. It
is needed for the shifted cocycle. The statement asserts all of the
following.

* Each index and Weyl element admit a transported change. For two
  such changes at the same index the raw images of any one child pair
  are related by `Moved` with $w'w^{-1}$.
* Every torus expansion admits `Representatives`. These consist of a
  base point over every index and Weyl elements carrying the base point
  above `K.q t` to `t`, with the identity at each base point. The
  relevant data are surjectivity of `K.q` and its orbit description.
* For an already fixed `K`, pointwise agreement with `Moved w` on all
  child pairs is equivalent to existence of a transport at $w$ and an
  alignment using that very change. There is no implication from
  `K.compatible` alone to this agreement.

Given the family of transports, `install` provides the torus expansion
with these raw maps. Its indexing set, action, forgetful map and
stabilizer data are those of `K`. `installed` exhibits its alignment
directly. This choice is made when forming the expansion. Replacing
raw maps in a previously fixed calculation would also require comparing
the associated admissible pairs and row data. No such invariance of a
local calculation is asserted here.
