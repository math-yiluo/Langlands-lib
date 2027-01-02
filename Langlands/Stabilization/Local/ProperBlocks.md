# From proper constant terms to trace interpolation

`ProperBlocks.Statement` is a conditional step for nonarchimedean fields
of characteristic zero. It relates the expression in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.3.3, p. 1161,
(1) and the remark, to the corollary and first symmetry remark in X.3.4,
pp. 1162–1163. The geometric expression is `Family.left + Family.right`
of `EllipticPairing`, with the signs, Weyl weights and elliptic measures
of that family.

## The comparison assumed

Fix the orbit realization \(D\), height coordinates \(e\) in a full
lattice and probability Haar measure \(\sigma\) on the ambient imaginary
twist torus. The ambient blocks \(B_i\) are fixed across tests, with
finitely many nonzero integrated terms per pair. For every relatively
cuspidal second test \(g\), `expansion` assumes a selection \(A\) of
proper inducing families and a finite matrix \(a\), valid for all first
tests \(f\). With \(x=(j,r)\), put \(\nu_x(s)=t_{jr}+q_j^*s\), where
\(t_{jr}\) is the selected shift. For the source \(R_j\) of the orbit,
`leviTrace` is
\[
 L_x(f,s)=\sum_k c_{jk}\operatorname{tr}
  (\tau_{jk,\nu_x(s)})(f_{\tilde M_j}).
\]
Here the test is `constantTest` in the parabolic chart of \(R_j\), with
the character of \(G\), the chart root factor, and its unipotent and
compact measures. The assumed geometric expression equals
\[
 \int\sum_{x,y}a_{xy}\overline{L_x(f,s)}\,L_y(g,s)\,d\sigma(s)
    +\sum_i D_i(f,g),
\]
where \(D_i\) is `AmbientBlocks.term`. For \(a_{xy}\ne0\) the two source
origins must have equal ambient height. In particular this holds within
one inducing chart. The selection also satisfies `compatible`, `expansion`
and `Elimination.outside`, the level relations, exceptional distribution
expansion and trace condition used for interpolation.

## Hypotheses and conclusion

`cuspidal` tests have vanishing invariant constant term at every proper
source Levi after every translation by the fixed split centre, including
the identity. The hypotheses require agreement of the two top orbital
terms on these tests, independence of the traces within each block on
these tests, distinct central characters on the height kernel, and
period stability of each block's trace span. Admissibility of the
character of \(G\), the normalized induction identity and the tempered
trace criterion are explicit inputs. The remaining named hypotheses
are the height, averaging and separation results for `AmbientBlocks`
and the interpolation and elimination results for X.3.4.

All the integrated ambient terms vanish on arbitrary pairs. The proper
terms give `Elimination.comparison` in induced trace coordinates, and
`Family.extension` follows. Thus vanishing for two small classes implies
vanishing for every first class and a relatively cuspidal second class.
The small classes retain the condition of `Twisted.tests` modulo
cuspidal classes. The result leaves the initial spectral comparison,
the selection conditions and the ambient basis properties as hypotheses.
