# A common frame after changing the parameter

`Langlands.Ngo.Local.DiscRamifiedFrameStatement` compares logarithmic
derivatives of a moving frame with a Borel factorization after substitution.
Work over $k$ with a split pinned affine group scheme $G$ and the associated
positive Borel $P$, unipotent radical $U$, and torus. Let $f:K\to L$ be a
field map over $k$ with $L$ separably closed. Write $R,F,E$ for fraction
fields of $K[[T]],L[[X]],L[[T]]$ respectively. Lean uses the same power
series type for the two parameters over $L$.

Suppose $g:F\to E$ acts on series by a map fixing the coefficients and
sending $X$ to the image of $\tau\in TK[[T]]$ under $f$, and $e:R\to E$
acts on series by applying $f$ to coefficients. For any $a\in G(R)$ and
$x\in G(F)$, one can choose $q\in P(E)$ and $u\in G(L[[T]])$ with
$$u=q\,e(a)\,g(x)$$
inside $G(E)$, simultaneously for the following derivatives.

Take a dual-number section $d$ on $L$ over $k$ constant on $f(K)$, its
coefficientwise section $D$ on series and any dual-number map on $F$ agreeing
with $D$ on $L[[X]]$. Suppose applying this last map to $x$ gives the constant
lift of $x$ times a kernel element $v$. Then applying $D$ to $u$ gives its
constant lift times a kernel element $w$ reducing into $\operatorname{Lie}P$.
Moreover
$$\operatorname{Ad}(u)(g_*v-w)$$
differs from the image of a toral Lie vector over $L[[T]]$ by a vector of
$\operatorname{Lie}U(E)$.

This is a derived step in the fixed flag dimension problem motivated by Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.7, pp. 46–47. It combines
Borel factorization for all coefficient derivatives with their compatibility
under substitution. The frame $a$ can be used for a constant splitting when
given. No such splitting is assumed of $a$ in the statement.
