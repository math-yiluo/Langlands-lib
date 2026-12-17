# Vanishing across a common perverse degree

Let $X$ be a separated scheme of finite type over a finite field $k$.
Take $\ell$ invertible in $k$ and let $P$ be pullback to
$X\times_k\overline k$. Suppose that $K$ lies in perverse degrees
at most $n$ and $M$ lies in perverse degrees at least $n$.

`PerverseOrthogonalityStatement` asserts that a morphism $f:K\to M$
vanishes if and only if $P(f)$ vanishes. This includes the case of
two perverse sheaves at degree zero.

Fix an embedding $\iota:\overline{\mathbf Q}_\ell\hookrightarrow\mathbf C$
and suppose $K$ has arithmetic weights at most $v$ and $M$ has
arithmetic weights at least $w$, where $v<w$ are real. Then every
morphism $K\to M$ vanishes. This remains true if the source is
replaced by ${}^p\tau_{\ge n}K$, the target by ${}^p\tau_{\le n}M$,
or both replacements are made together. All four assertions concern
morphisms over $k$ and use only the weight hypotheses on $K$ and $M$.

The first assertion is a consequence of conservativity, compatibility
with perverse truncations and the orthogonality axiom of a t-structure.
The weight assertion combines it with `ArithmeticVanishingStatement`
in degree zero and the universal properties of truncations. The
geometric vanishing input follows the weight argument of Beilinson,
Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
Proposition 5.1.15(iii), printed p. 129. Here the strict gap supplies
the positive lower bound in degree zero.
