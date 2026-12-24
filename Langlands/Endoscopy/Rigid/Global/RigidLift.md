# Rigid lifts with a prescribed quotient cocycle

Kaletha, *Global rigid inner forms*, §3.6, Lemma 3.6.1, gives surjectivity
onto ordinary cohomology of the quotient. In §4.3, a specified inner twist
calls for a rigid lift of a particular adjoint cocycle. This module derives
the corresponding lifting assertions for a central quotient of smooth
Galois groups of points $1\to A\to G\to Q\to 1$ with $A$ abelian.
Here smoothness means local constancy of the orbit maps for the discrete
coefficients.

For a global gerbe $E$ and a Galois cocycle $c$ in $Q$, `RigidLift` is the
type of rigid cocycles $z$ with projection $c(\operatorname{pr}(e))$ at
every $e\in E$. If a rigid class maps to $[c]$, choose a representative
$z$ and lift the element in $Q$ relating its quotient cocycle to $c$ to
some $g\in G$. Then
\[
 e\longmapsto g^{-1}z(e)\,{}^{\operatorname{pr}(e)}g
\]
is locally constant by smoothness and projects to the specified cocycle.
Its band values therefore lie in the central kernel. This proves
`exists_representative` without arithmetic assumptions. The image criterion
in `RigidBoundary` now identifies existence of such a lift for continuous
$c$ with membership of the boundary of $[c]$ in the image of $\Theta$.

For finite $A$, smoothness passes to $A$ by injectivity of its inclusion.
Assuming `ThetaSurjectivityStatement`, an admissible tower and the prescribed
finite images of $E$, `surjective_of_finiteCondition` applies the criterion
to every class, without requiring commutativity of $G$. The theorem
`nonempty_rigidLift` gives existence for each locally constant $c$.
`canonicalGerbeLift` uses `CanonicalClassStatement` as well to choose one
such lift for the canonical gerbe. This choice need not be unique. For
§4.3 the intended groups of points are those of the simply connected
cover, its center and the adjoint group.
