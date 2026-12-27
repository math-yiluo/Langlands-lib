# Absolute simple roots over a restricted wall

This is a root datum calculation for the reflection method used here in
studying the normalization comparison of Mœglin–Waldspurger I.6.3 (13).
It provides the simple coordinates used on adjoint tori, independently of
the field in which the coordinates take values.

Throughout the wall calculation and both sections we assume that the
diagram twist $\theta$ preserves the original absolute simple roots
`D.simple`, as it does for a pinned twist. This is the separate hypothesis
`hb` in addition to the chamber data.

Let $y$ be the regular cocharacter of `AdjacentChamber` and $r$ the
indivisible restricted root of its wall. Under `hb`, every absolute root
restricts to an indivisible restricted root or twice such a root, where
indivisibility means that the half does not occur as a restricted root.
Regularity on positive directions handles both signs, so pulling $y$ up
by the diagram map gives a regular functional on the absolute root system.
`absolute_base`
uses `AbsoluteWord.orient` and transports the original base by the inverse
Weyl element to obtain this positive system.

If $0<\alpha(y)<r(y)$, the restriction of $\alpha$ has nonnegative
value on the reflected cocharacter. `smaller` checks this on the two
choices of sign for an indivisible root, using preservation of signs away
from the wall. `absolute_smaller` includes the doubled restrictions.
Thus a lift of $r$ cannot be a sum of two positive roots. The two
summands would satisfy the strict bounds, but the sum takes the negative
value $-r(y)$ after reflection. `simple` applies the indecomposability
criterion. Conversely, a lift of $2r$ is the sum of two lifts of $r$
by `double_fibre_pair`, giving `simple_iff` over this ray.

`simpleCoordinates` extends assigned values by one and uses the integral
simple root basis to form a point of the adjoint torus. The construction
is multiplicative by equality on that basis. For any injectively indexed
family of lifts of $r$, `rootSection_apply` and `corootSection_apply`
recover every specified value on the root lattice and the coroot lattice,
respectively. The second construction uses the flipped base, with the
same simple indices.
