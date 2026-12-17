# Meeting the walls and attaining the maximal pair

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 5.4.8,
printed p. 97, uses a transverse parameter to attain the upper bound
on the monodromy pair. This formulation separates the argument on the
smooth connected curve from the construction of that parameter.

Let \(f:C\to X\) be a surjection of smooth proper geometrically
connected curves over an algebraically closed field \(k\). Let \(D\)
be a line bundle on \(X\) with \(\deg D>2g_X\). A `WallSection f D` is
a section of \(f^*D\), expressed as a module map from the structure
sheaf. A zero at a rational point means the pullback of this map to
that point is zero.

`MaximalMonodromyStatement` first asserts that every such section has
a rational zero. One way to see why the bound suffices is to use
Riemann–Roch on \(X\). There are at least two independent sections of
\(D\), which remain independent on pullback by surjectivity and
reducedness of \(X\). A section with no zero would trivialize \(f^*D\)
while \(C\) has only constant global functions.

Let a group \(G\) act on the underlying scheme of \(C\), and let \(R\)
generate a subgroup \(H\). Suppose that each \(r\in R\) fixes all
rational zeros of some wall section. For every \(x\in C\) with
component inertia contained in \(H\), the asserted pair of inertia and
component stabilizer at \(x\) is \((H,G)\). Indeed the whole curve is
the marked component and each generator fixes a geometric point on it.
If this pair occurs among the values of a monotone labelling of a
finite frontier stratification of an irreducible scheme, with first
coordinate bounded by \(H\), it occurs at the greatest stratum.

For the intended application \(C\) is the smooth connected split
cameral curve, \(G=W\rtimes\Theta\), \(H=W\) in the first factor,
and the sections are evaluations of roots on the tautological Cartan
coordinate. The geometric inputs are the existence of a suitable
transverse parameter, connectedness of this cover, and the action of
the reflections on the root hyperplanes.
