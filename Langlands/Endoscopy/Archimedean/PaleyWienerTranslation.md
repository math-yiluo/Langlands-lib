# Imaginary translations and reindexing

`PW.PaleyWienerTranslationStatement` isolates the estimate for a change
of spectral parameters in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, IV.1.6, p. 438. It uses the seminorms and
inductive limit of IV.1.3, p. 430. In particular, the common shift from
`MultiplierNormalizationStatement` acts by an imaginary translation
when the zero representatives are changed.

Let $P,Q$ be two sets of Paley–Wiener data. An `AffineChange P Q` specifies
an index map $j\mapsto i(j)$ from $Q$ to $P$ and complex affine isometries
$u_j$ from the $j$-th parameter space onto the $i(j)$-th one. Require
$$
\|\operatorname{Re}u_j(w)\|=\|\operatorname{Re}w\|,
\qquad
|d_P(i(j))-d_Q(j)|+\|u_j(0)\|\le K
$$
for all $j,w$, with a common $K$. Pullback sends $f$ to the family
$g_j(w)=f_{i(j)}(u_j(w))$. The constructor `AffineChange.shift` uses
the identity index map and $u_j(w)=z_j+w$ for any uniformly bounded
family of imaginary parameters.

For a bijective index map the statement gives an inverse change with
the same bound. The two maps act continuously on each fixed-radius
space. In either direction the degree $N$ seminorm increases by at most
the factor $(1+K)^N$. The pullbacks induce a linear homeomorphism of
the locally convex inductive limits. Applying this result to indices
with different infinitesimal characters requires a bound on the
change of their sizes as in the displayed hypothesis.
