# Determinant covariance of the paired Levi extensions

`ExtensionDeterminantStatement` concerns a proper presentation $q$ of a
tempered parameter at $x$, with even orthogonal residual group at $y$.
Write $a$ for the class of a residual occurrence vector $s$. Assume the
ambient determinant kills the central relation. Its value on the image
of $a$ by the block inclusion is the residual determinant of $s$.

Let $\chi$ be a character of the ambient group whose restriction to the
parabolic is the sign of the residual component after Levi projection.
For every inducing class $c$ there is another class $d$ and **one** linear
equivalence $e$ of their inducing spaces satisfying

$$
 \chi(t)e(\pi_c(\operatorname{pr}(t))v)=\pi_d(\operatorname{pr}(t))e(v)
 \qquad(t\in P).
$$

For every signed Weyl element $w$ and residual vector $s$ covered by the
comparison, the paired extensions $A_c=R.\mathrm{extension}(q,w,a,c)$ and
$A_d$ satisfy

$$
 A_d e = (-1)^{\det(s)} e A_c.
$$

Here $\det(s)$ is in $\mathbf Z/2$. In particular the two extensions
commute with transport by $e$ when $s=0$, as for a pure GL reflection.
This formula concerns the extension on the inducing space. A sign from
the representative in the normalized integral is a separate matter.

The hypotheses include parameter presentations at $x,y$, multiplicity
freeness at $y$, ECR2 for strictly smaller tempered data of that group,
signed lifts, involutive block automorphisms and the product measure data
`LeviFactors`. Away from split $O(0)$, `ResidualComponent` at zero supplies
the residual determinant action. A pair $(w,s)$ is covered when there is
a residual representative with `ResidualComponent` and a
`LeviProduct.Matching` for that pair. This includes the matched trace
normalization, a nonzero GL comparison, residual transfer and the specified
conditions on sums of tests. At split $O(0)$ assume `TrivialEndpoint`.
Every pair is then covered without a comparison at the parabolic.

This is a derived use of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, §1.10, p. 30 and Lemma 6.3.1,
pp. 106–107, for the classical comparison in Appendix D.2, pp. 181–182.
The product trace determines the scalar on each inducing class, and the
residual determinant permutation changes that scalar by its character on
$s$. No determinant permutation of the ambient packet or local intertwining
relation at its rank is assumed.
