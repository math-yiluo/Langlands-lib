# Principal fiber averaging on a twisted conjugation slice

Let \(R\) be a complete finite-dimensional normed algebra over a proper
nontrivially normed field. Let \(S\) be the fixed subalgebra of an
algebra automorphism \(\alpha\) of \(R\), and \(V\) an open subset of the
conjugation submersion domain in \(S\). Use the induced topologies on the
slice and the saturation. Write \(j\) for the inclusion of \(S^\times\) into the ambient
unit group. `twistedSliceToSaturation` sends \((g,y)\) to the point
\(\pi(g,y)=g\,j(1+y)\alpha(g)^{-1}\) in the image of the translated
twisted conjugation map. The differential is surjective at each point
of the slice. The strict derivative neighborhood theorem gives openness
in the ambient algebra, which passes to its unit group.

Assume \(V\) is invariant under \(S^\times\)-conjugation and that an
intertwiner \(r(1+x)=(1+y)\alpha(r)\) with \(x,y\in V\) is fixed by
\(\alpha\). If two slice pairs have the same image, the ratio of
their conjugators is such an intertwiner. Its inverse is also fixed,
so the ratio lifts to a unit \(h\) of \(S\). The two pairs then differ
by the transformation \((g,y)\mapsto(gh,h^{-1}yh)\). Conversely
this transformation preserves the image, since \(\alpha(h)=h\).

For locally compact totally disconnected ambient units and slice
and a left Haar measure on the Borel space \(S^\times\),
`exists_twistedSlicePrincipalAveraging` applies the principal product
averaging theorem of `PrincipalProductAveraging` to these fibers.
The resulting surjective linear map on Schwartz–Bruhat tests averages
the test evaluated at \((gh,h^{-1}yh)\) over \(h\) for each point
\(\pi(g,y)\). This is the twisted counterpart of the principal
fiber construction in `LieSlicePrincipalAveraging`. It uses the
translated conjugation map and differential from `SemisimpleDescentPushforward`
and `SemisimpleConjugationSubmersion`.
