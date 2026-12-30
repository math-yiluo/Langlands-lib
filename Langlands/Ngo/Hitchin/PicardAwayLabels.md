# Local Picard classes away from marked points

For a topological space with a commutative group at each point and a
finite set \(s\) of marks, `awayClasses` is the subgroup of the product
consisting of families trivial on \(s\) and supported on a finite set
of closed points. The union of two such supports works for the product.

Apply this to the local centralizer Grassmannians on a smooth separated
integral curve with Noetherian underlying space over an algebraically
closed field. Take disc coordinates at every point, a parameter over
the ground field, and a commutative group scheme over the parameter
space that is affine, flat and locally of finite presentation.

`markedPart` restricts the local classes of a rational Picard frame to
\(s\), while `awayPart` replaces their values on \(s\) by the identity.
Spreading the frame over a complement of finitely many closed points
provides the support bound. In `rationalLabels_split` the original
family is the product of the away part with the marked part extended
by the identity. The proof evaluates at a point and distinguishes
membership in \(s\).

For the principal map and the realization, take a smooth affine group
scheme on the curve acting on \(V\), an invariant map to the parameter
space, a Higgs object at the parameter and a stabilizer evaluation.
Let \(g\) be a rational centralizer point, \(A,D\) two away classes and
\(z\) a tuple at the marks. Write \(e(z)\) for extension by the identity.
`principalLabels_split_iff` gives
\[
 \pi(g) A = D e(z) \quad\Longleftrightarrow\quad
 \pi(g)|_s=z\ \text{ and }\ \pi(g)_{\rm away} A=D.
\]
Restriction proves each component of the forward implication. The
reverse uses the product decomposition and commutativity.

An `AwayRepresentative` of \(A\) consists of a Picard torsor with a
rational frame having precisely these local classes. To obtain it in
`realizeAway`, choose a finite closed support, use geometric reference
sections there with all of \(V\) as the open, and glue the restricted
tuple. By `rationalLabels_loopRationalFrame` the resulting generic
frame realizes the extension by the identity, which equals \(A\) by
the choice of support.
