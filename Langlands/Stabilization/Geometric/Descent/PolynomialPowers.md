# Interpolating unipotent powers in a closed subgroup

A rational Jordan product in Arthur, *A stable trace formula II. Global
descent formulas*, §1, (1.4), uses a unipotent point in a connected
centralizer. The following characteristic-zero criterion lets one pass
from a positive power in a closed subgroup to the original unipotent
point. This is an auxiliary algebraic argument for that application.
It uses the polynomial families of `GroupScheme.JordanComponents.SpectralPoint`
and the closed immersion lifting lemma in `GroupScheme.JordanComponents.ClosedLift`.

For a component $C$ over $F$, `PolynomialPowers C x` means that there
is a point over $F[T]$ whose specializations at all nonnegative integers
$k$ are $x^k$. In a representation with matrix $M$ at $x$, the $d$-th
forward difference of the resulting polynomial matrix at $k$ equals
$(M-1)^d M^k$, by induction on $d$. Taking $k=0$ and $d$ greater than
all entry degrees gives nilpotence of $M-1$. This proves `unipotent`.

For a closed embedding $f:D\to C$, assume $x$ is unipotent and
$f(p)=x^e$ with $e>0$. In a closed linear embedding of $C$ use the
binomial polynomial family for powers $x^{eT}$. It lies in the image of
$D$ at each nonnegative integer $k$, with preimage $p^k$. The closed
immersion lifting lemma applies since a polynomial vanishing at all
these integers is zero. Injectivity in the chosen representations
identifies the specializations of the lift. In particular its value at
$1/e$ maps to $x$. This proves `interpolate`. Taking $e=1$ yields
`of_map`, so unipotence of an image under a closed embedding implies
unipotence of the point in the subgroup.
