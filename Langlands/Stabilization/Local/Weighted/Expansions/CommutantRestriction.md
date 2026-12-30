# Spectral restriction with an endomorphism in the trace

In Mœglin–Waldspurger, vol. 1, III.2.4, pp. 329–332, the action used
for the character in (3) can include a normalized intertwiner. On the
ambient space $\widetilde H=H$, write $\pi$ for the ordinary action
and $\widetilde\pi(x)=\pi(x)T$. The right covariance law says that $T$
commutes with $\pi$. In particular at the base point $t$ one has
$\widetilde\pi(t)=\pi(t)T$.

`CommutantRestrictionStatement` extends the formula of (2), p. 328, to
any commuting endomorphism $T$ on an admissible smooth finite-length
representation of $H$, under the hypotheses of `FiniteRestrictionStatement`.
The distribution $f\mapsto\operatorname{tr}(\pi(f)T)$ belongs to the span
of ambient irreducible characters. Its image under the unique spectral
restriction map is
$$
\phi\longmapsto
\operatorname{tr}\big((\pi\circ i)(\phi)\,\pi(t)T\big).
$$
Both integrated actions use their respective fixed Haar measures.
When $\pi(t)T$ is invertible and permutes a finite decomposition as in
`TwistBlocks`, this image is the sum of the twisted distributions on
the fixed summands. In particular a decomposition with no fixed summand
gives zero. The statement supplies the trace step for (3) and (7) given
the operator and block data. It does not require semisimplicity or select
a normalization of intertwining operators.
