# Proof of boundedness by torus translation

`CharacterAction.boundedTranslation` proves `BoundedTranslationStatement`.
Write $S=L^{\mathbb N}$ and let $g:A\to S$ be the original point.

Fix a degree $m$ and choose a finite family $1=\sum_k x_k y_k$ in which
$x_k$ has degree $m$ and $y_k$ has degree $-m$. In coordinate $i$ choose
$j(i)$ maximizing the multiplicative valuation of $g(y_k)_i$. The identity
for $1$ implies $d_i=g(y_{j(i)})_i\ne 0$. Every $g(y_k)/d$ is integral,
so it lies in $B$. A coordinatewise selection from finitely many elements
of $B$ also belongs to $B$, since all indicator sequences belong to $B$.
For $z$ of degree $m$, each $g(zy_k)$ is bounded by the invariant
hypothesis, so the selection $g(z)d$ belongs to $B$. For $w$ of degree
$-m$, use

$$g(w)d^{-1}=\sum_k g(wx_k)g(y_k)d^{-1}\in B.$$

By the divisibility hypothesis replace $d$ by a power $e^n$ with
$e^n/d$ and $d/e^n$ both bounded. The two bounds survive this replacement.
Do this for every degree in a basis of $M$ and extend the choices of $e$
to a character $t$. Evaluating the coaction on homogeneous elements now
shows that $t^n g$ is bounded on the basis degrees and their negatives.
It agrees with $g$ on degree zero.

For the translated point, if the pieces of degrees $m$ and $p$ are
bounded, the piece of degree $m+p$ is bounded by writing any element $z$
in it as $\sum_k x_k(zy_k)$ using the dual family for $m$. Thus degrees
which are bounded together with their opposites form a subgroup containing
the basis. This is all of $M$. Summing the finitely many homogeneous
projections of each element gives the conclusion.
