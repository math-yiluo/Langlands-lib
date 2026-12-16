# The regular module of the kernel of the zero Levi projection

The extension from the zero Levi pair to the real parabolic pair has an
unchanged compact group. The module `kernelRegular` supplies the free factor
for `realSplitInduction`, an instance of `SplitPairInduction`. This construction
uses the split maps of `VoganRealProjection` and the injectivity theorem for
the enveloping map of an inclusion of finite dimensional Lie algebras.

Write $r$ for the projection followed by the section, $N$ for its kernel,
and $j$ for insertion of parabolic elements in the ambient enveloping
algebra. The parabolic action on that algebra is
\[
    X\cdot a=j(X)a-a j(rX).
\]
The commutator identity follows by expansion since the left and right
multiplications commute. The compact group acts by the ambient adjoint action.
Equivariance follows from equivariance of $r$ and $j$. Compact orbits lie in
finite dimensional ambient orbit spans, and matrix coefficients are continuous
by restriction. For a compact tangent vector $X$, we have $rX=X$, so the
formula reduces to the adjoint differential. Composing the geometric maps
through the intermediate pair gives the required ambient tangent.

The image of $U(N)$ is stable under the compact action by induction on
products of generators. It is stable under commutators with all $j(X)$
because $N$ is an ideal and commutation is a derivation. The displayed action
is the sum of left multiplication by $j(X-rX)$ and commutation with $j(rX)$,
so it too preserves the image. Restricting gives `kernelRegular` with
coordinates `kernelCoord` induced by the injection of $U(N)$. In these
coordinates the kernel acts by left multiplication, the section kills the
unit, and the compact group fixes it.
