# Conjugating a lattice along a cocharacter in a local chart

`ChartContractionStatement` abstracts the geometric estimates of
`Langlands.Endoscopy.SplitBC.SplitContractionStatement` for use with the
ambient group in `TwistedFiltrationStatement`. It allows a change of norm
through a common constant and uses a compact set for the coordinates
required by `ExponentialCoordinatesStatement`.

Let $E$ be a normed space over a nontrivially normed field $F$. Take a
chart $e$ from $E$ to a topological group $G$, defined at zero with
$e(0)=1$, a homomorphism $a:F^\times\to G$, a compact open additive
subgroup $L$ of $E$, subgroups $U,Q$ of $G$ and continuous linear maps
$q,d(t)$ on $E$. Assume that $d(t)$ represents conjugation by $a(t)$
whenever both arguments of the chart lie in its source. In a fixed
neighborhood of zero, for every $t$, assume that $a(t)e(y)a(t)^{-1}$
belongs to $U$ exactly when $q(y)=y$ and to $Q$ exactly when $q(y)=0$.

For a constant $C>0$ and all $0<|t|\le 1$, assume

* $\|d(t^{-1})y\|\le |t|^2 C\|y\|$ if $q(y)=y$,
* $\|d(t)y\|\le C\|y\|$ if $q(y)=0$.

Assume also that for each $s\in F^\times$ of norm less than one and
each $u\in U$, the conjugates $a(s^n)^{-1}ua(s^n)$ tend to the identity.

There exist such an $s$ and a compact set $S\subseteq E$ with the
following properties. Put $t_n=s^n$, so $t_n\to0$. For every sequence
of open subgroups satisfying $K_n=a(t_n)e(t_nL)a(t_n)^{-1}$ for all
large $n$, each $u\in U$ eventually belongs to $K_n$, and for every open
subgroup $J$ of $G$ we eventually have $Q\cap K_n\subseteq J$. On a tail,
$U\cap K_n$ increases, $Q\cap K_n$ decreases, and each element of
$U\cap K_{n+1}$ has the form $a(t_n)e(y)a(t_n)^{-1}$ for some $y\in t_n S$
with $q(y)=y$. Existence of the open subgroups is a separate issue.
