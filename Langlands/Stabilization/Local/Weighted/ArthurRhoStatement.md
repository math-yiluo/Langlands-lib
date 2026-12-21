# The largest Laurent exponent and the pole index

James Arthur, *The local behaviour of weighted orbital integrals*, Duke
Math. J. 56 (1988), §3, printed pp. 237–238, defines the scalar before
(3.4) using the largest exponent $k$ with a coefficient nonzero somewhere
on the unipotent class times the opposite radical. `ArthurRhoLaurent`
states the analytic calculation comparing this prescription with `rhoArt`.

Along a cocharacter $\nu$ with $\beta\circ\nu(z)=z^m$, $m\ne 0$,
put $D(z)=z^m-z^{-m}$. Let $f_{t,v}$ be `ArthurRho.orbitVector` for
$u'=tut^{-1}$, $t\in M$, and $v\in\overline N_\beta$. Suppose that
$D^k f_{t,v}$ on a punctured neighbourhood of one has an analytic
extension with value $c(t,v)$ at one, and that $c(t,v)\ne0$ for at
least one pair. This is the leading term condition obtained by clearing
the denominator in Arthur’s expansion. It allows $k=0$.

In characteristic zero $D$ has a simple zero at one since $D'(1)=2m$.
Consequently each $f_{t,v}$ is meromorphic with pole index at most $k$,
and its order is exactly $-k$ wherever $c(t,v)\ne0$. Thus $k$ is the
maximum of `ArthurRho.poleIndices` and for $\omega(\check\beta)>0$,

$$
\operatorname{rhoArt}=k/\omega(\check\beta).
$$

This comparison uses the leading term condition as a hypothesis. The
existence of the expansion for a particular algebraic representation
requires the geometric calculation of §3.
