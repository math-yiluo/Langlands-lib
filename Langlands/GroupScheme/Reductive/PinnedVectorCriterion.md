# Recognizing a pinned isomorphism by its simple-root vectors

Let \(p,q\) be split pinnings of groups over the same field. Suppose a
group isomorphism \(f\) carries the included torus of \(p\) to that of
\(q\) by an isomorphism \(t\). Suppose also that the differential of
\(f\) sends each chosen simple-root vector to the chosen vector
indexed by a given bijection \(b\) of the simple roots.

`SplitPinning.isoOfRootVectors` constructs a pinned isomorphism with
group map \(f\), torus map \(t\), and simple-root bijection \(b\).
This criterion lets one recognize compatibility with a pinning after
checking the torus and the images of the actual Lie vectors.

The proof applies `lieKernelHomLinear_mem_weightSpace_of_transport`.
The image vector has both the transported weight and the weight
specified by \(b\). These weights agree because the vector is nonzero
and distinct weight spaces for a split torus are disjoint.

The comparison in `GeometricRootDatumComparison` gives the full root
datum equivalence contravariantly. Inverting its index bijection gives
the desired map on roots. Its character and cocharacter formulas imply
the root and coroot equations. Injectivity of the root map identifies
the restriction to simple roots with \(b\), whose surjectivity gives
the reverse implication for membership in the simple system.
