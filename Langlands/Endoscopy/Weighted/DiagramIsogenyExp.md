# Lifting the exponential through the inverse differential

`DiagramIsogenyExpStatement` connects the rational factorization
$\gamma=\exp(Y)\epsilon$ of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.1, p. 147, with the inverse map in §5.3 (1), p. 151,
and the exponential defining $\varphi$ on p. 152. It isolates the torus
calculation before the splitting into derived and central directions.

Over a characteristic zero nonarchimedean local field $F$, let
$j:R\to G$ and $i:T\to G$ be maximal tori in a connected reductive
group. Let $q:W\to T$ and $r:T\to W$ be maps of tori with
$q\circ r=[n]_T$ for a positive integer $n$ prime to the residue
characteristic. In the unramified diagram $G$ is the connected
centralizer of $\epsilon$, $T$ is its chosen torus `Q.pair.B`,
$W$ is the neutral fixed torus and $q$ is the restriction of the
quotient to $W$. The relation is `DiagramNormInverse.right`.
Only this one composition is needed for the statement, so $q$ may
have a positive-dimensional kernel in this more general setting.

The two maximal tori are geometrically conjugate. Assume the
Waldspurger bound for $R$ and let $u\in R(F)$ be topologically
unipotent. The proposition asks for a topologically nilpotent
logarithm $Y$ of $u$ whose image under $dj$ is a topologically
nilpotent logarithm of $j(u)$. For **every** geometric conjugation
$h$ taking $j$ to $i$ via a torus isomorphism, it asks for a
geometric graph pair $(X,t)$ on $T$ satisfying
$$
  di(X)=\operatorname{Ad}(h)dj(Y),\qquad i(t)=h j(u) h^{-1}.
$$
All character values at $t$ are given by a common function of the
corresponding differentials at $X$, taking zero to one. There must
also be a geometric graph pair $(Z,a)$ on $W$ with
$$
  dq(Z)=X,\qquad nZ=dr(X),\qquad q(a)=t .
$$
Thus when $q$ is an isogeny the Lie transport is precisely
$(dq)^{-1}$.

The reason for the denominator condition is that $Y/n$ is still
topologically nilpotent on the rational torus. The rational exponential
of §4.1, p. 141, applies to both vectors. One can transport their
graph pairs to $G$, conjugate by $h$ and restrict to $T$. Applying $r$
to the pair for $X/n$ yields the required lift. Its image by $q$ has
Lie coordinate $X$ by the composition relation and hence group
coordinate $t$ by uniqueness. This argument needs no exponential
bound for $G$ or for a field extension.
