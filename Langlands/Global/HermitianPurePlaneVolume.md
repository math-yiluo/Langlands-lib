# Finite covolume of the hyperbolic plane group

For a finite dimensional simple rational algebra in which every nonzero
element is a unit, with involution of the second kind,
`hasFiniteHaarDomain_purePlane` proves finite adelic covolume for the
rational isometries of `extendedFramePair` with empty diagonal block.

For any symmetric unit $a$, `adelicPurePlaneFrame` acts trivially on an
additional line of coefficient $a$ at the real and finite adelic factors.
By `mem_frameStabilizer_coeff` the target stabilizer is precisely the
product of the two groups fixing the first basis vector. The range and
injectivity results for `purePlaneFrame` thus give a bijection. Continuity
holds factor by factor and the open mapping theorem applies since the
source is locally compact and second countable and the target is a closed
subgroup of a locally compact Hausdorff group. This gives the topological
isomorphism `adelicPurePlaneEquiv`.

The inverse image of the rational subgroup consists of the rational plane
isometries. One inclusion follows from `purePlaneFrame_extend`. For the
other, injectivity of `frameDiagonal` shows that a rational isometry whose
adelic image fixes the axis already fixes it rationally. Apply
`exists_purePlaneFrame` over the rationals and use injectivity of the
adelic map. Finally take $a=1$ and use `HasFiniteHaarDomain.map` on the
inverse isomorphism with the finite mass from `exists_framePlane_mass`.
