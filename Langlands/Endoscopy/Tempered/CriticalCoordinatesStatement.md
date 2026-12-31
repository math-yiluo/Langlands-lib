# Standard coordinates from local factors of the adelic group

`CriticalCoordinatesStatement` is an internal sufficient condition for `StandardCharts` in `CriticalSatakeStatement`. It applies in rank \(r+1\) over number fields \(K/F\) with compact additive adele quotient of \(K\). Fix a normalized Levi `H` at a Hecke stage \(X\), standard coordinates and a nonzero complex multiplier \(\tau_w\) at each finite place of \(K\).

Assume that the compact groups of \(X\) come from `AdelicLevels`, and that the local spherical characters at good places are in the image of the Frobenius evaluation `X.U.eval`. Identify the adelic group of \(X\) with \(\mathrm{GL}_{r+1}(\mathbb A_K)\) by a group isomorphism \(e\). Assume a complex linear isometric equivalence of the two canonical \(L^2\) spaces intertwining the **untwisted** right actions through \(e\).

`StandardFactors` gives the following data off a finite set of good base places \(p\), for every \(w\mid p\).

* A homomorphism \(j\) from \(\mathrm{GL}_{r+1}(K_w)\) to the local group at \(p\) agrees with adelic insertion under \(e\). The preimage of the compact group at \(p\) is \(S=\mathrm{GL}_{r+1}(\mathcal O_w)\). Each element of that compact group is a product of an element of \(j(S)\) and an element centralizing the image of \(j\).
* On the image of the standard diagonal with \(i\) uniformizers, the normalizing character of `H.B` has value \(\tau_w^i\).
* For each Frobenius lift, take its power by the inertia degree of \(w\) over \(F\) and restrict to the indicated coordinate submatrix. Its characteristic polynomial has the form \(\prod_{u\in U}(X-u)\) for a multiset \(U\) of \(r+1\) units. The evaluation of its original Frobenius class on each of the indicated diagonals equals `standardHeckeScalar` for \(U\), with the normalization of `Unramified.HeckeOperators`.

Then each irreducible subrepresentation of the normalized main action admits the subrepresentation and nonzero outside-fixed vector of `StandardCharts`. In particular, for every system of standard spherical spectra on the transported subrepresentation at the places above almost every good \(p\), the eigenclass of the vector has the prescribed coordinate polynomials with roots multiplied by \(\tau_w\). The local hypotheses concern the groups and their Satake maps independently of any constituents. The conclusion leaves construction of the adelic identification, local factors and Satake maps as inputs.
