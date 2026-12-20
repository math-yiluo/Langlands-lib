# Arithmetic vanishing across a weight gap

Let $X$ be a separated scheme of finite type over a finite field $k$,
let $\ell$ be invertible in $k$, and choose an embedding
$\iota:\overline{\mathbf Q}_\ell\hookrightarrow\mathbf C$.
Take $K,M$ in the bounded constructible derived category of arithmetic
complexes on $X$. Test the upper weight bound $v$ on the Weil realization
of $K$, and the lower bound $w$ by the upper bound $-w$ on the Verdier
dual of the Weil realization of $M$.

`ArithmeticExtVanishingStatement` says that, for every integer $i$,

$$v+1<w+i \quad\Longrightarrow\quad
\operatorname{Hom}_{X}(K,M[i])=0.$$

In particular, it asserts `PureExtVanishing` in each perverse degree $n$.
For two pure objects $A,B$ in that degree with weights $v<w$, the case
$i=1$ kills every arithmetic connecting morphism $A\to B[1]$. Thus an
extension with lighter quotient and heavier subobject splits over $k$.

The shifted inequality comes from requiring positive lower weights in
both degrees zero and minus one of the cohomology of the shifted internal
Hom. This is the two-degree argument of Beilinson, Bernstein and Deligne,
*Faisceaux pervers*, Astérisque 100 (1982), Proposition 5.1.15, p. 129,
with real weight bounds. The degree-one case is the splitting input for
the ordering of pure factors in Theorem 5.3.5 and Lemma 5.3.6, pp. 136–137.
