# All-pairs and all-sequence classes in degree one

For a module sheaf and a finite ordered affine cover, a cochain indexed by all
pairs gives a cochain indexed by maps from `Fin 2`. The value at `σ` is the
section indexed by `(σ 0, σ 1)`, restricted to the intersection of that tuple.
The all-pairs cocycle identity gives vanishing of the all-sequence differential
by its three face terms. Projection to increasing tuples takes this cocycle to
the alternating cocycle used by `allPairsH1Map`.

`cohomologyIso_allPairsCocycle` identifies the two classes in actual derived
cohomology for a quasi-coherent module on a scheme separated over an affine
base. The degree-one alternating comparison sends the homology projection of
a cycle to the quotient class of its cochain. This follows by following the
cycle inclusion and homology projection through the short-complex isomorphisms
in `cechHomologyOneEquiv`. Then `cohomologyIso_restrictIncreasing` identifies
the derived comparisons of the two resolutions.
