# A common geometric Lie vector for the transported classes

Let $K$ be an algebraic closure of a field $F$ of characteristic zero.
Take a pinned group $g$ with geometric torus $T_g$, a map
$i:T_g\to M_K$ into an affine group and
$x\in K\otimes_{\mathbb Z}X_*(T_g)$. The set `diagramTorusImages`
uses the tangent vectors on $T_g$ with specified character values,
maps them by $di$ and identifies the result with a vector in
$\operatorname{Lie}(M)(K)$. The values are the coefficients of
$\epsilon$ in the characters evaluated over the dual numbers.

`DiagramToralTransportStatement` first asserts that for the values
given by pairing with $x$, this set is a singleton $\{Z_0\}$.
The same $Z_0$ works for all the following comparisons.

Let $n$ have geometric torus $T_n$ with inclusion $j_n$, let
$f:n\to M$ be defined over $F$, and take a subgroup $N\subset M(K)$
and $y\in M(K)$. The hypothesis `IsDiagramTorusTransport` asks for
an isomorphism $d:T_g\to T_n$ inducing the specified cocharacter
identification $e$ and satisfying
$$
  f_K\circ j_n\circ d=\operatorname{Int}(ya)\circ i
  \qquad\text{for some }a\in N.
$$
Let $X$ be the character values obtained by pairing with
$(1\otimes e)x$, and let $W$ be the images under $dj_n$ of torus
vectors with these values. Then $W$ is nonempty and the rational
locus `stableToralClass` consists exactly of the vectors whose scalar
extensions are conjugate under $n(K)$ to a member of $W$. For each
$w\in W$ the statement gives
$$
  \operatorname{Ad}(y^{-1})\,df(w)=\operatorname{Ad}(a)Z_0
  \qquad\text{for some }a\in N.
$$
No rational member of the transported class is required.

This is the differential comparison behind Waldspurger, *À propos
du lemme fondamental pondéré tordu*, §§5.3–5.4, pp. 151–152, and
the rational cocharacter maps of *L’endoscopie tordue n’est pas si
tordue*, manuscript §3.6, pp. 33–34. In these coordinates take
$x$ to be `diagramSecondCoordinates`, including the central term,
and $e$ to be `DiagramShiftData.inner`. The group $n$ is the connected
centralizer in $M$ of $y\eta y^{-1}$, and $N$ is that of $\eta$ on
geometric points. The factor $a$ allows conjugating the maximal torus
in the connected centralizer before transporting it by $y$.
