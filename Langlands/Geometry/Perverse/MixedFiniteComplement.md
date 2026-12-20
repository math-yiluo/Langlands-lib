# Mixedness with a relatively finite exceptional set

Let $k$ be a finite field, $\ell$ a prime invertible in $k$ and
$\iota:\overline{\mathbf Q}_\ell\to\mathbf C$ an embedding. Let $K$ be a
bounded constructible Weil complex on a separated finite type $k$-scheme
$X$. For a quasi-compact open immersion $j:U\to X$,
`MixedFiniteComplementStatement` first asserts the existence of an
isomorphism $j^*D_X K\simeq D_U j^*K$.

Let $i:Z\to X$ be a closed immersion complementary to $j$. Let
$f:X\to Y$ be a separated finite type morphism to another separated
finite type $k$-scheme. Assume $f i$ is finite. If $j^*K$ and $Rf_!K$
are $\iota$-mixed of weights at most $a$ and $b$ respectively, then $K$
is $\iota$-mixed of weights at most $\max(a+1,b)$. The term $a+1$ comes
from the shift of $R(fj)_!j^*K$ in the rotated localization triangle.
In particular $K$ is mixed if and only if both $j^*K$ and $Rf_!K$ are.

If $f$ is proper, $D_X K$ is mixed if and only if both $D_U j^*K$ and
$D_Y Rf_! K$ are mixed. This criterion uses duality for proper direct
image. It does not assume that duality preserves mixedness in general.

These are relative forms of the argument following triangle (2) in
Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980),
§6.1.8, pp. 244–245. The explicit upper bound refines the mixedness
argument using `FiniteWeightDetectionStatement`.
