# A volume bound uniform in the number of vertices of one type

Let \(\nu\) be additive Haar measure on matrices. On a given compact subset
of the general linear group, `chart_compact` bounds the prescribed group
Haar measure on compact subsets by a constant times their additive volume.
It uses `unitsAffineHaar` on the integral subgroup \(K\), then a finite
cover by translates. Each additive automorphism scales volume by a positive
constant. Right multiplication by an element of \(K\) has factor one
because it preserves the compact open set \(K\) of positive volume.

For each vertex \(x\) of a fixed Cartan type \(a\), write its representative
as \(X=u t_a l\), with \(u,l\in K\). Its `packet` consists of matrices
\(k\in K\) for which \(kt_a\) represents \(x\). Distinct vertices of this
type have disjoint packets.

Suppose \(g\in S_x\) is bounded by \(R\) and \(X^{-1}g\theta(X)\) by
\(m\). The coordinate estimates of [Displacement](Displacement.md) give
\(|a_i+a_{n-1-i}|\le2n(R+m)\). For a diagonal integral power matrix
\(D=t_d\) with nonnegative exponents and any integral scalar \(z\), put
\[
 M=g+z u D\theta(u)^{-1},\qquad b=1+R+m+2n(R+m).
\]
`pack_mem` places \(u+\pi^b M\theta(u)\) in the packet at \(x\). Indeed,
after factoring out \(u\), the perturbation of the identity has level at
least one both before and after conjugation by \(t_a\). The bound on
opposite coordinates controls the change from twisted to ordinary
conjugation, and \(D\) commutes with \(t_a\).

Let \(p>0\) be the additive scaling factor of multiplication by \(\pi\).
The affine map just used has volume factor \(p^b\). Suppose the translates
for \(i\in I\) given by \(z_i\) have multiplicity at most \(D_0\) at each
matrix for fixed \(x\). Integration of their indicators followed by
summation over the disjoint packets proves `mass_by_type`,
\[
 |I|p^b\sum_{x\text{ of type }a}\nu(S_x)\le D_0\nu(K).
\]
Here the sets \(S_x\) are compact and are viewed as sets of matrices.

## Origin

This is an internal step of the [local trace proof](../HarrisClozelLocalTraceProof.md).
The application is the regular-set nonvanishing used in L. Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), proof of Proposition 4.11, printed pp. 129–130
after (4.21). The auxiliary argument here is derived directly for that application.
