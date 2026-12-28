# Equisingular slices along an intermediate split center

In the descent argument of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.7, pp. 199–203, one fixes a
general-position element of the split center of an intermediate Levi
and approaches it through the split center of the smaller Levi. This
module treats the equisingularity needed at the intermediate element.
The point formula for an equisingular element is the one of II.1.2,
pp. 185–186. The application to the twisted comparison is in II.4.5–7,
pp. 304–308.

## A rational motion

Let `C` give coordinates for a split torus and let `i` map it to the
ambient group of a `SliceChart B`. Write `z(r)` for the image of the
point with coordinates `r`. The data `B.Motion C i S label` consist of

* a factorization of the cocharacter defining the chart Levi through `i`,
* inclusion of the nonzero root coordinates for `i` in `S`,
* a rational point `x` whose twisted adjoint action fixes `i`, and
* for sufficiently small shifts in general position, a representative
  of `label r` with coordinate `z(r)` times the coordinate of `x`.

These are hypotheses on the geometry and the choice of labels. In
particular the definition does not require nonvanishing of the relative
determinant. The normalized integral data are part of `B`.

The torus is commutative, so conjugating by a point of its image fixes
`i`. In `ShiftCoordinates.point_shifts` this gives the fixed torus at
every translate, and the multiplication law for twisted adjoint actions
gives the shift identity. Applying `shiftCentralizer` to this family at
the identity proves `ShiftCoordinates.generic` in characteristic zero.
The centralizer of the entire torus lies in the centralizer of the
factored cocharacter, as seen by testing commutation on the universal
point of the multiplicative group. Thus the fixed directions at the
translated point lie in the chart Levi. The class criterion now proves
`Motion.nonzero`. Applying the chart's slice theorem gives `Motion.unit`,
both `UnitData` and the pointwise class property `AtClass`.

## Simultaneous use on an interval

`InductionRows.SliceMotions` uses one set of torus coordinates for the
intermediate Levi `L`. For every `R` between `L` and `H` it asks for a
chart and motion as above. The class at `R` is obtained by first mapping
the shift into the smaller Levi's coordinates by the lattice matrix,
then applying the label action and the induction map on classes.
`SliceMotions.slices` intersects the resulting finitely many eventual
conditions. It gives exactly the slice field of `Stages.IntervalTests`
at a specified initial label, with the chart spaces in the indicated
universes. The root comparison at the endpoint, induced orbital pairs
and detection by tests are separate inputs to interval descent.
