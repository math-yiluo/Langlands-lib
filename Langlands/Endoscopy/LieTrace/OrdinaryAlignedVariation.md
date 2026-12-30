# Variation from a prescribed toral chart

Let $F$ be a nonarchimedean local field of characteristic zero with algebraic closure $K$. Fix an ordinary context with ambient and quasi-split group both $G$, with `HasPinnedDualGroups`, identity twist and trivial twisting cochain. Suppose `OrdinaryGeometry` holds. Let $Y$ be an endoscopic toral parameter with regular ambient coordinates $X$. Take $y$ in its endoscopic stable toral class and $x$ in the ambient stable toral class of $X$.

`OrdinaryGeometry.variation_at_chart` allows the base point $z$ and its torus $T_z$ to be prescribed by any `OrdinaryToralChart` $Q$ for $X$. Suppose $r$ is a Galois-fixed dual point on $T_z$ whose pullback by $Q.e$ is the given adjusted point. Choose representatives of the rational classes based at $z$ and a torus class isomorphism satisfying `IsTorusClassMap`. For a class $i$ whose representative has endpoint in the rational orbit of $x$, the result is

$$\Delta(y,x)=\operatorname{classWeight}_z(r^{-1},i)\,\Delta(y,z).$$

This leaves the value at the chosen base point explicit. The new step beyond `OrdinaryGeometry.variation` is to produce a diagram with this very target chart and dual point.

## Comparing the charts

Fix a chart $P$ for $y$ and an isomorphism $f$ between the pinned tori inducing the prescribed map $\ell$ on cocharacters. `OrdinaryContext.ToralAlignment` records a rational isomorphism $a:T_y\to T_z$ carrying the indicated Lie point to the other and satisfying

$$a_K\circ P.e=Q.e\circ f.$$

The structure itself makes sense over a field extension. In the setting above, `ToralAlignment.nonempty` descends the isomorphism $Q.e\circ f\circ P.e^{-1}$ by `chartEquivariant` and checks the tangent condition after extension. The equation exhibits admissibility in `image`. In `realizesDual`, the fixed dual point from `IsAdjustedPoint.existsUnique_realizesDual` agrees with $r$ on all cocharacters obtained by applying $Q.e$ to $\ell\nu$. These exhaust the lattice, so $r$ realizes the adjusted point in every endoscopic chart.

Using the same $P$ and $f$ with a chart $R$ at $x$ gives a second rational isomorphism $b:T_y\to T_x$. The comparison $a\circ b^{-1}$ takes the toral element at $x$ to that at $z$. It carries $R.e$ to $Q.e$ after extension. Evaluating both conjugation identities on the preimage of a point under $R.e$ proves that the comparison acts on $K$-points by conjugation by $Q.g\,R.g^{-1}$. By `exists_coverPoints_mul_torusPoints` this element factors as the projection of a point in the simply connected cover of the derived group times an element of $T_x(K)$. The last factor centralizes $T_x$, giving `exists_inner` and the required diagram. The variation formula now follows from `OrdinaryGeometry.variation`.
