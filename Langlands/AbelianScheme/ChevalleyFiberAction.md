# An abelian action on a geometric fibre

Let $P$ be a smooth commutative group scheme of relative dimension $d$
over a scheme $S$. Fix $x:\operatorname{Spec} K\to S$ with $K$ algebraically
closed and algebraic over a finite field. Suppose the affine dimension at
the image of the unique point of $\operatorname{Spec} K$ is $\delta$.

`ChevalleyFiberActionStatement` gives the neutral component $i:H\to P_x$,
a geometric Chevalley quotient $q:H\to A$ with kernel of dimension
$\delta$, and a homomorphism $a:A\to H$ with $q\circ a=[N]_A$ for some
positive integer $N$. The abelian variety $A$ has dimension $d-\delta$.
The map $i\circ a$ is finite. For every $P$-action on an $S$-scheme $X$
with affine geometric stabilizers, the pullback action on $X_x$ restricted
along $i\circ a$ has finite geometric stabilizers. The stabilizers here
are schemes, so finiteness allows nonreduced fibres.

This combines the affine dimension of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §7.1.5, printed p. 112, with the reduction in the proof
of Corollary 7.5.4, p. 124. The neutral component is closed over the
field. The Chevalley dimension formula and invariance of affine dimension
under base change identify the dimension of the quotient. A quasi-lift as
in Proposition 7.5.3 gives a finite homomorphism. Its composite with the
inclusion preserves affineness of geometric stabilizers under restriction.
Properness of the abelian variety then gives finiteness.
