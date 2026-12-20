# Separable matrix equations on centralizer slices

For a square matrix \(a\) over a field \(F\) and a polynomial \(p\in F[X]\),
`SeparableSlice.commutingRoots a p` is the set of matrices commuting with
\(a\) and annihilated by \(p\). Suppose \(F\) has a Hausdorff ring topology,
\(p\) is separable and \(p(a)=0\). Then `rigidity` gives two facts useful
for adjoint orbits.

* In some neighborhood of \(a\), the only member of `commutingRoots a p`
  is \(a\).
* If \([a,[a,y]]=0\) then \([a,y]=0\).

The first assertion controls other roots in a slice through \(a\).
The second makes the intersection of the kernel and image of
\(\operatorname{ad}(a)\) trivial.

## Divided differences

`difference` works in a topological associative \(F\)-algebra. Fix \(a\)
and put \(d=ay-yb\). Induction on the polynomial constructs a continuous
function \(q_p\) of \(b\) such that
\[
 q_p(a)=p'(a), \qquad q_p(b)d=p(a)y-yp(b)\quad\text{if }bd=db.
\]
The function vanishes for constants and is additive in \(p\).
For the multiplication step use \(q_{pX}(b)=q_p(b)b+p(a)\).
The commutation hypothesis permits moving \(b\) across \(d\).

For matrices, Bézout's identity for \(p,p'\) gives a left inverse to
\(p'(a)\), hence invertibility. By continuity of the determinant,
\(q_p(b)\) remains invertible near \(a\). Taking \(y=1\) with \(b\) a
commuting root gives \(a=b\). Taking \(b=a\) gives the assertion about
the double commutator.

## Choice of polynomial

For a geometrically semisimple matrix in the sense of
`GroupScheme.Lie.IsGeometricallySemisimpleMatrix`, `separable_minpoly`
shows that its minimal polynomial is separable even over an imperfect
field. Over the algebraic closure this follows from squarefreeness of
the minimal polynomial of a semisimple endomorphism and perfectness.

To descend, `minpoly_map` proves that the matrix minimal polynomial
commutes with any field extension \(E/F\). The extended polynomial is
monic and annihilates the extended matrix. For minimality, choose an
\(F\)-linear retraction \(L:E\to F\) of the scalar inclusion. Apply it
to the coefficients of the minimal polynomial over \(E\). The resulting
polynomial has leading coefficient one, and entrywise application of
\(L\) to the matrix equation shows it annihilates the original matrix,
since all powers have entries in the image of \(F\). This gives the
reverse degree bound. Separability now descends along the field map.
