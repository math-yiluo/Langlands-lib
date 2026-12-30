# Matching a product action to the quotient by the radical

Ngô uses a quasi-lift of the abelian quotient to obtain freeness in
Corollary 7.5.4 of *Le lemme fondamental pour les algèbres de Lie*
(p. 124). The comparison with a larger support in Lemma 7.7.5 (p. 130)
uses a linear section of the abelian quotient on Tate spaces.
`CapProjectionStatement` gives a criterion for passing from individual
cap operators to such a section in suitable coordinates.

Let $c:H\otimes A\to A$ be a morphism of bounded constructible complexes
on a scheme with Noetherian underlying space. Fix a point $x$ and write
$T=H^{-1}(H)_x$, $M=\bigoplus_m H^m(A)_x$ and
$F=\overline{\mathbf Q}_\ell$. Let $D:T\to\operatorname{End}_F(M)$ be
`derivedCap` for $c$ at $x$. Take a coefficient pairing on $H^{-1}(H)$
and a surjection $p:T\to V$ to a finite dimensional $F$-space whose
kernel is the radical of the fibre pairing. Assume a linear map
$j:V\to T$ such that $pj$ is invertible. For a quasi-lift the intended
composite is multiplication by a nonzero integer.

Suppose $M$ is free over $\bigwedge_F V$, with compatible scalars and
the product retract of `IsCapProduct`. Assume that for each $v\in V$
some $w\in V$ satisfies $D(jw)z=\iota(v)z$ for all $z\in M$.
No linear dependence of the choices $w$ on $v$ is required.

Then there are an automorphism $e$ of $V$ and a surjection $q:T\to V$
with the same radical kernel, satisfying $qje=1$ and
$D(je(v))z=\iota(v)z$. In particular the product retract can be realized
with lifts along $q$ as in `HasCapProductModel`. This criterion requires
the comparison of the geometric homology map with the quotient by the
radical and the calculation of the stalk operators as inputs.
