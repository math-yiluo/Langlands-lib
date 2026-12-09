# Commensurability of prime-to-\(p\) Tate lattices

`primeToIntegralFiniteAdeleModule` restricts the rational away adelic action
to the integral away adeles. `awayIntegralImage` is the submodule formed by
the image of the actual integral away Tate group. The integral scalar
comparison shows that the image is closed under the restricted action.

`exists_primeTo_lattice_bounds` works at a point over an algebraically closed
field on a base where all positive prime-to-\(p\) indices are invertible. For
any finite basis of the rational away Tate module over the away finite
adeles, the integral adelic span of that basis and the integral Tate image
each contain one common prime-to-\(p\) multiple of the other.

The integral Tate basis comes from `geometricAwayIntegral`. The localized
scalar comparison clears the denominators of the coordinates of its images
in the chosen rational basis, giving the first inclusion.
`exists_nsmul_eq_toRational` clears the denominators of the rational basis
vectors in the other direction. Products give common positive denominators for both
finite families. The prime \(p\) is a unit in the integral away adeles, as
seen in their product of local integer rings, so one can cancel the
\(p\)-part of the combined denominator inside both submodules. These are the
two bounds used in the lattice normalization in Lan's thesis (2008), proof of
Proposition 1.4.3.3, printed p. 161.
