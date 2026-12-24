# The term at a bounded representative

This is a construction for the ordinary Jordan decomposition used in
Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–13. It starts with a bounded representative of a rational class
above the semisimple orbit of the ambient label. The set of places
contains all infinite places.

`GlobalCentralTorus.Character.comap` pulls an automorphic character back
along a torus morphism. Naturality on rational points proves triviality
on principal elements. Pullback also preserves unitarity.

Take a global descendant, a local descendant whose maps localize its
inclusion, and an isomorphism from the descendant central torus to the
ambient one respecting their global embeddings. Use the pullback character
on the descendant. `RationalFibre.BoundedRep.jordanSlice` takes the rational
tuple for the point of the slice. Its height and local semisimplicity come
from `FibreSlice`. The corresponding central identities and the inclusion
of the descendant height domain follow from `DescendantHeight`. The two
given global compatibility equations give `localizes_jordanSlice`.

`invariantTerm` uses this slice with the supplied test space, distribution
basis, coefficient families, conjugation compatibility, ordinary germ
transport and basis property. These analytic data are hypotheses. The
lift is the specified rational tuple by construction, and the ambient
label lies on this slice by `mem_ordinaryLabels`. The term has exactly
the given source point (`invariantTerm_atRep`) and recovers the original
rational fibre index (`invariantTerm_fibre`).
