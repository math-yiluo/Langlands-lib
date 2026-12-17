# Local duality in the pinned complex group

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.6.1–1.6.4,
pp. 15–16, uses the duality between local H¹ of a reductive group and
components of the fixed centre of the dual group, and the compatibility
of this pairing with maximal torus inclusion. `PinnedDualityStatement`
states these results for a quasi-split group G, a maximal torus inclusion
i from T to G, a nonarchimedean local field F and a separable closure K.
The fields are in `Type 0` for the complex group realization. The statement
allows positive characteristic and ramification.

`maximalPinning` takes a finite Galois splitting field of T, embeds it
into K, and uses the resulting splitting to choose a pinning with the
specified torus. The based datum D therefore has the geometric
cocharacters of T as its coweight lattice. The action s on D is the
star action of this pinning.

`PinnedDualityAt` includes the local torus and reductive class and
duality statements, the criterion comparing fixed points with sections
of the pinned centre and finiteness of its group of components. The
coordinate map L in this predicate is the identity for `maximalPinning`.
There is a unique continuous injection j on fixed points with the
prescribed evaluation coordinates and a unique homomorphism p on
components compatible with j and the following character rule.

For the reductive class bijection b, there is a unique isomorphism e
from components of the fixed pinned centre to characters of H¹(F,G)
with the group law from b, satisfying both conditions below.

* Each fixed central point z is represented by a fixed character κ on
  the algebraic fundamental group restricting to j(z). The value of e
  on the component of z at x equals the evaluation of κ on b(x) in
  torsion coinvariants.
* For every normalized torus duality isomorphism eT, component c and
  torus class x, the identity
  \(e_T(p(c))(x) = e(c)(i_* x)\) holds. The map on cohomology is
  `schemeH1Map` induced by i on geometric points.

`PinnedDualityReductionStatement` states the deduction from
`TorusFundamentalStatement`, `MaximalTorusQuotientStatement`,
`PinnedCentreStatement` and `TorusRestrictionStatement`. The geometric
comparison identifies fixed characters on the integral fundamental group
with points of the pinned fixed centre. Transporting the restriction map
and the normalized character isomorphism along this comparison yields
the two evaluation conditions. This module states the reduction and the
unconditional result.
