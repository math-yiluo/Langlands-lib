# Central averaging on almost compact tests

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3,
pp. 56–57, needs rapid decay in the local height **modulo** the heights
of the prescribed central subgroup. A model for passing to central
character is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue* II, VIII.2.2, pp. 957–958. The unnumbered integrals after (1)
use a compact lift of the input and average the almost compact output.
On p. 958 they appeal to VIII.1.6(3) for compact support along the
central variable. The construction below gives a sufficient support
criterion and a coefficient estimate on ordinary group tests. It does
not identify a particular stable map with this construction.

Let \(D\) be a discrete height chart on \(G\), with heights in \(B\).
The projection \(q\) identifies two heights precisely when they differ
by the linear height of an element of the closed central subgroup \(Z\).
The submodule `cosetTests D q` consists of almost compact tests \(\phi\)
which agree with a compact test on each height coset, allowing a different
test on every coset. Suppose the heights of the support project to a
finite set under a map \(p\) injective on each such coset. Cutting by
the indicator of the finitely many possible heights in one coset gives
the required compact test (`mem_cosetTests_of_finite`).

Assume the fibres of the linear height on \(Z\) are compact. For a smooth
unitary character \(\omega\) and Haar measure \(dz\), `centralAcAverage`
is the linear map given by
\[
 A\phi(g)=\int_Z \omega(z)\phi(zg)\,dz .
\]
The entire integrand agrees with that of a compact lift on the coset
of \(D(g)\), proving integrability. Centrality preserves the original
bi-invariance. The slice at any height agrees with the corresponding
slice of the compact lift's average. The same lift works at \(g\) and
\(zg\), giving the transformation law with \(\omega(z)^{-1}\).

Suppose \(U(L_z f)=\omega(z)U(f)\), where \(L_z f(g)=f(z^{-1}g)\).
Write \(\phi_b\) for the compact slice at \(b\), and \(Z^0\) for the
kernel of the linear height on \(Z\). Applying `distribution_centralAverage`
to a lift on the coset of \(x\) proves `distribution_centralAcAverage`
\[
 U((A\phi)_x)=\operatorname{vol}_{dz}(Z^0)
   \sum_{b:\,q(b)=q(x)} U(\phi_b).
\]
The sum uses counting measure. The volume factor remains explicit.
The comparison needs no continuity of \(U\) on infinite sums.

For a discrete additive subgroup \(L\) of a finite-dimensional real normed
space, take \(B=L\) and the canonical quotient by `centralPeriods`.
If the original coefficients are rapid, `Rapid.fibre_decay` applies to
the injection of each fibre into \(L\). Scalar multiplication by the
kernel volume preserves `rapidSequences`. Thus `rapid_centralAcAverage`
gives rapid decay in the quotient norm for any section, including when
the quotient has torsion.
