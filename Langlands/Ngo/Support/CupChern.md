# Removing the Tate twist from the first Chern class

Let $\ell$ be prime and $X$ a separated scheme of finite type over a field
$K$ of positive characteristic different from $\ell$. In the bounded
constructible category with coefficients $\overline{\mathbf Q}_\ell$,
`CupTwistIso` denotes an isomorphism $t:\mathbf 1(1)[2]\simeq\mathbf 1[2]$.
For a line bundle $L$, `cupChern` is the Kummer class `firstChern` followed
by $t$. It is an ordinary class in degree two.

`CupChernStatement` asserts the following.

* A trivialization exists if $K$ is separably closed.
* For any two trivializations, the $d$th powers of the resulting classes
  in the total cup ring vanish simultaneously, for every $d\geq 0$.
* Given a trivialization on $X$ and a $K$-map $g:Y\to X$ with $Y$ also
  separated of finite type, one can choose a trivialization on $Y$ for
  which $g^*c_1(L)=c_1(g^*L)$ in ordinary cohomology for every $L$ on $X$.

The last two assertions do not require separable closedness. The choice
for $Y$ can depend on the map and on the trivialization on $X$.

This is an auxiliary comparison for the hyperplane class in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 7.5.1
(p. 122). It permits testing nonvanishing on an orbit after pullback.
The statement makes no assertion of hard Lefschetz or of nonvanishing.
