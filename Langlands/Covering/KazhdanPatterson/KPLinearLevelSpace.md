# Finite-dimensional levels in a canonical cuspidal closure

`kpLinearLevelSpace` imposes open local levels at all places of a finite
set $V$ on `kpLinearSphericalSpace`, which already imposes the standard
compact at infinity and spherical invariance outside $V$. The local levels
here are subgroups of the matrix groups over the finite completions.

`kpLinearLevelSpace_finite` proves that this space is finite-dimensional
for every cuspidal operator realization trivial on the split centre.
The argument combines the canonical completion theorem for the band inner
product with joint admissibility of cuspidal realizations.

Use the isometric embedding of the completion onto the canonical closure
to lift a level vector. Adelic equivariance and compatibility of the
completed action transport all the invariances. At finite places this
uses `kpLinearPlaceMap_adelic` and the identification of local integral
and spherical subgroups. The completed finite orbit is continuous by
smoothness on the original realization. Thus `kpLinearJointLevel_fixed`
gives a common open subgroup of the finite adelic group fixing the lifted
vectors. At infinity they are fixed by the completed compact action.

Joint admissibility supplies joint vector recovery, so `mem_kpJointLevelSpan`
puts these vectors in the finite-dimensional evaluation span for the common
level and trivial compact type. Its image under the embedding bounds the
level space. Consequently `kpLinearLevelSpace_traceClass` applies the
finite-range trace-class criterion to any bounded endomorphism of the
closure whose image satisfies these invariances.
