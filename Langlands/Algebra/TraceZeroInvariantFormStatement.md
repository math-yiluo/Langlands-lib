# Invariant forms on trace-zero endomorphisms

`Langlands.CentralSimple.TraceZeroInvariantFormStatement` concerns a field
extension $E/K$ in characteristic zero and a finite-dimensional $E$-space
$V$ with the compatible $K$-module structure. Let $S$ be the kernel of
$\operatorname{tr}_E$ on $\operatorname{End}_E(V)$. For any nonzero
symmetric $K$-bilinear form $B$ on $S$ satisfying
$B([x,y],z)=B(x,[y,z])$, the assertion is that some surjective $K$-linear
functional $l:E\to K$ gives

$$B(x,y)=l(\operatorname{tr}_E(xy)) \quad(x,y\in S).$$

The statement expresses the bracket by matrix commutators of the underlying
endomorphisms. These have trace zero by cyclicity. There is no requirement
that $E/K$ be finite.

This is an internal criterion for recognizing the split side of a division
block in `KottwitzHilbert.TraceDecomposition`. An ambient Killing form
restricts to a symmetric invariant form on a Lie subalgebra. For a split
special linear factor viewed by restriction of scalars, a nonzero such
restriction should therefore yield exactly a transfer of the trace of
the square. The expected formula follows by pairing opposite matrix units,
using the bracket to relate their coefficients and then to recover the
pairings of differences of diagonal units. The statement does not assert
nonvanishing of a particular restriction or compatibility with a specific
inner twist.
