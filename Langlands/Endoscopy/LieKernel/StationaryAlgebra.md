# Rational critical points and their Hessians

This module proves the two algebraic assertions of `StationaryPhaseStatement` by Lie algebra and stabilizer calculations. The phase is the one in Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII. For a regular pair $x,y$, write $\mathfrak t$ for the Lie centralizer of $y$ and $B$ for the invariant pairing.

## The rational intersection

For a regular $z\in\mathfrak t$, the torus fixing $y$ fixes $z$ by `CartanToral.torus_le`. Interchanging $y$ and $z$ gives equality of stabilizers. The equivalence in `WeylCartanFacts.cartan_eq_iff_torus_eq` gives equality of Lie centralizers.

If the intersection of the rational orbit of $x$ with $\mathfrak t$ is nonempty, fix $z$ in it. Every other point is $t\cdot z$ for a rational group element $t$. Both $t\cdot z$ and $t^{-1}\cdot z$ commute with $z$, by equivariance of the bracket. Thus $t$ normalizes the torus of $z$. By `CartanToral.exists_finset` the normalizer is covered by finitely many translates of this torus. Each translate contributes at most one point. This proves `finite_intersection`, including the empty case.

## The quotient form

The maps $h\mapsto -[z,h]$ and $k\mapsto [y,k]$ both factor through the quotient by $\mathfrak t$. Composing them with $B$ gives
$$
 q_z(\bar h,\bar k)=B([h,z],[y,k]).
$$
Infinitesimal invariance at $z$ moves the first bracket across $B$. Jacobi and $[z,y]=0$ give $[z,[y,k]]=[y,[z,k]]$. Symmetry of $B$ and infinitesimal invariance at $y$ now give symmetry of $q_z$. If $\bar h$ is in its left radical, nondegeneracy of $B$ gives $[y,[h,z]]=0$. Then $[z,h]$ belongs to the kernel and the image of $\operatorname{ad} z$. Their intersection is zero by `OrbitMeasuresProof.cartan_disjoint_range`, so $\bar h=0$. Symmetry gives the other radical. `exists_forms` chooses these forms simultaneously on the finite intersection.

The companion lemma `form_skew` extends `OrbitMeasuresProof.form_skew` from regular first arguments to every Lie direction $v$. By openness of the regular set, $x+a v$ is regular for some nonzero scalar $a$ close to zero. Subtracting the identity at $x$ from the one at $x+a v$ and cancelling $a$ gives the required identity.
