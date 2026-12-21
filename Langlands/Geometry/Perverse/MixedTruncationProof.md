# Mixed perverse truncation by induction on closed subsets

`mixedTruncation` proves [MixedTruncationStatement](MixedTruncation.md).
Let $X$ be separated of finite type over a finite field $k$, let $\ell$
be a prime invertible in $k$ and fix a complex embedding $\iota$ of the
coefficient field. Write $t$ for the middle perverse t-structure and
$t_{\le n},t_{\ge n}$ for its truncations. We prove preservation of
mixedness, with no specified upper weight bound on these truncations.

## Removing the part above a cut

Let $K$ be mixed and $f:Y\to X$ an open or closed immersion. Suppose
there is a distinguished triangle
$$
 A\longrightarrow f^*K\longrightarrow B\longrightarrow A[1]
$$
with $A\in{}^pD^{\le n}$ and $B\in{}^pD^{\ge n+1}$, where $B$ is mixed.
In `removeUpperPart`, take the fibre $C$ of the adjoint map $K\to Rf_*B$.
The [direct image and triangle properties](ArithmeticMixedProof.md) give
mixedness of $C$. Since $Rf_*B$ still has perverse lower bound $n+1$,
the map $t_{\le n}C\to t_{\le n}K$ is invertible. Pull back the fibre
triangle along $f$. The adjunction counit $f^*Rf_*B\to B$ is invertible,
and the triangle identities identify the second arrow with the given
map to $B$. Comparison of distinguished triangles gives $f^*C\simeq A$.

## Finding the cut on an open

On a nonempty reduced scheme choose a nonempty smooth irreducible open
$j:U\to X$ of dimension $d$ on which $t_{\le n}K$ has lisse cohomology.
The open restriction of the truncation triangle retains its perverse
bounds. By [lisseSupportBound](LisseSupportBoundProof.md), the left term
is ordinarily bounded above by $m=n-d$. By
[ordinary_of_ge](OrdinaryBoundsProof.md) the right term is ordinarily
bounded below by $n+1-d$, hence also by $m$.

The weaker lower bound $m$ suffices in `mixed_third_of_ordinary_bounds`.
Indeed, for a triangle $A\to M\to B\to A[1]$ with these ordinary bounds,
$H^q A\to H^q M$ is monic for every $q$. For $q\le m$ the preceding term
$H^{q-1}B$ vanishes, and for $q>m$ the source vanishes. Thus if $M$ is
mixed, [arithmeticWeightLE_of_ordinary](OrdinaryMixedProof.md) gives an
upper weight bound for $A$, and triangle closure gives mixedness of $B$.
Here $M=j^*K$ is mixed by pullback. Applying the fibre construction to
this triangle gives a mixed $C$ with $j^*C\in{}^pD^{\le n}$ and
$t_{\le n}C\simeq t_{\le n}K$.

## The closed complement and perverse cohomology

For the closed complement $i:Z\to X$, `closedRange_lt_of_disjoint`
justifies the strict decrease in the induction on closed subsets. Apply
the induction hypothesis to $i^*C$ to obtain mixedness of
$t_{\le n}i^*C$. The truncation triangle gives mixedness of
$t_{\ge n+1}i^*C$. In `finishClosed` the fibre construction for $i$
now gives a mixed complex $D$ with $i^*D\in{}^pD^{\le n}$ and
$t_{\le n}D\simeq t_{\le n}C$. Also $j^*D\simeq j^*C$ since
$j^*Ri_*=0$. The upper bound on both restrictions implies the global
upper bound, so $D\simeq t_{\le n}D\simeq t_{\le n}K$.

The same closed immersion argument transfers the reduced case to any
scheme at the same induction step. The reduction is surjective on points,
so its pullback alone detects the upper bound. On the empty scheme the
stalk test gives vanishing.

The triangle for the cut at $n-1$ now gives mixedness of $t_{\ge n}K$.
Applying both truncations at zero to $K[i]$ gives mixedness of
${}^pH^i K$. Conversely, if all these objects are mixed, so are the
shifts ${}^pH^i K[-i]$. By [perverseExtensions](PerverseExtensionsProof.md)
the bounded complex $K$ is obtained from these factors by finitely many
extensions and is therefore mixed.
