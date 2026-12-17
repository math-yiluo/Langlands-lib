# Matched convolution powers at infinity

`KPTraceArchPowersStatement` is an internal analytic statement for the removal of the infinite places in the trace comparison. The formulation comes from the hypotheses of `KPTraceCoverData.MatchedPowers.comparison`. Simultaneous matching of powers is useful because the spectral argument extracts multiplicities from traces of even powers of self-adjoint operators. This is an intermediate problem suggested by the argument using powers, without attributing this formulation to the original trace identity.

Fix a number field with compact additive adelic quotient, a nonzero covering degree with a primitive root of that order in the field, rank `r+1` with `0 < r`, and `KPTraceCoverData` for any twist. Take a linear cuspidal index with trivial split centre, spherical at infinity, its central character and a compatible genuine central character of the covering group. The two families of local characters restrict these via `PlaceCharacters`. Give the local centres arbitrary Haar measures for their Borel structures. Use Borel structures on the local covering groups and on the finite product of the infinite covering groups.

The assertion asks for local covering Haar measures, a Haar measure on that product and `MatchedPowers` for these data. Concretely,

* The linear smooth compact kernels and the products of the covering factors at infinity are scaled convolution powers of self-adjoint initial tests. Index zero means the initial test. Each convolution step allows a fixed positive scale on each side. The initial linear operator on the given source is nonzero.
* The product Haar measure is invariant under inversion. At index one the covering product gives a trace class integrated operator in every isometric, strongly continuous, topologically irreducible Hilbert representation in `KPTraceSmoothing`.
* At every odd index the local factors at infinity are continuous and compactly supported, with the covering ones anti-genuine. The ordinary factors satisfy `kpTraceLinearArchSmooth` and multiply to the prescribed linear kernel. The covering factors admit the local convolution presentations of `kpTraceArchConvolution`.
* After the specified central averages, `kpTraceInfiniteMatch` holds at each odd index. Thus for every rational element whose power is regular elliptic there is a star family compatible with the finite coordinates and the rational splitting, giving the Weyl-weighted orbital equalities at all infinite places.

The factors at finite places in these families are unconstrained. This statement imposes no conclusion on the global discrete spectrum of the cover. The module states the analytic assertion without proving it.
