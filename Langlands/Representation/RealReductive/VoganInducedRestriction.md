# Projectivity on restriction to a complementary Lie subalgebra

Let $N,B$ be Lie subalgebras of a finite-dimensional complex Lie algebra
$L$ that give a vector space decomposition $L=N\oplus B$. Take a complex
algebra map $i:A\to U(L)$ with image in the image of $U(B)$ and an
$A$-module $E$. The action `inducedRestriction` on
$U(L)\otimes_A E$ is left multiplication by $N$.

`lift_induced_into_range` gives the lifting property of this action.
If $p:W\to D$ intertwines $N$ and an $N$-map $f$ from the induced
space into $D$ takes values in the range of $p$, then there is an
$N$-map $g$ into $W$ with $p g=f$.

First take $p$ surjective and choose a linear section $s$. For each
$e\in E$ form $F_e(a)=f(a\otimes e)$. These maps on $U(L)$ intertwine
left multiplication by $U(N)$. The PBW isomorphism `complementRestriction`
identifies such a map with its restriction to $U(B)$. Apply $s$ in these
coordinates using `complementLift` to obtain $G_e$. Right multiplication
by an element of $U(B)$ preserves the complementary coordinates, so a
relation $F_e(a i(b))=F_{b e}(a)$ persists for $G$. This follows by
restricting both sides to $U(B)$ and using injectivity of restriction.
Thus $(a,e)\mapsto G_e(a)$ descends through the balancing relations.
Left covariance and `complementLift_section` give the two required
identities on pure tensors, hence on the quotient. For arbitrary $p$,
apply this result to the surjection onto its range.

This internal PBW argument is designed for the restriction of compact
Levi induction to the nilradical in the comparison of resolutions for
Vogan, *Representations of Real Reductive Lie Groups* (1981), Theorem
6.6.15, printed pp. 420–421. It uses only a vector space complement
by a Lie subalgebra and requires no group equivariance of the lift.
