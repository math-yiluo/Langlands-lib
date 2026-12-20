# The dual image from local cameral data

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3
and its proof on pp. 72–73, deduces a global description of dual Picard
components from the neutral calculation and the local dual images.
This module carries out that deduction for points over an algebraically
closed coefficient field `F`.

Given an additive identification `E` of a group with integral cocharacter
coinvariants, `cocharacterProjection E` projects to coinvariants and
transports back by the inverse identification. It is surjective. Its dual
image is the fixed subgroup by `Local.coinvariantDualEquiv`. The local
version `localCocharacterProjection` uses a multiplicative identification
as in `Local.RealizesPicardDual`.

`NeutralKernel.Support.cameralDualImage` works with a neutral inclusion
as in `NeutralBoundary`, a based datum `R`, an action `α` on the datum,
and a pair `Q` of subgroups of the extended Weyl group. It uses these inputs.

* The global neutral components are identified by `E` with coinvariants for
  the action of `Q.2`.
* Branches cover the exceptional points. Their local Weyl images embedded
  into the extended group generate `Q.1`.
* At each branch the local component sequence is exact with surjective
  projection. It comes with the neutral identification `e`, the centre
  identification `j` and `Local.RealizesPicardDual`.
* Local boundary labels cover the fibre component group. Whenever a
  cocharacter represents a local boundary value under `e`, its image under
  `cocharacterProjection E` equals the global boundary of that label.

The projection to the full Picard components is the neutral projection
followed by extension of structure group. Both are surjective. The proof
forms a `BoundaryComparison` at each branch and applies `dualImage_iff`.
The local factorization clause of `Local.RealizesPicardDual` gives containment
of each local image in `dualRootWeyl`. By `cameralReflectionSubgroup_range_iff`
and the supremum description of `Q.1`, these are precisely the inertia
condition in `componentDualPoints`. The other condition is the neutral
fixed-point calculation. The result is conditional on the listed geometric
identifications and concerns the image on characters.
