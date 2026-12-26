# Uniform error bounds for exponential Whittaker coordinates

`exponentialCoordinates` proves `ExponentialCoordinatesStatement` at the
full generality of its two universe parameters. It combines
`Tempered.exponentialProduct`, `Tempered.exponentialFactor`,
`TwistedLattice.shrink` and `Tempered.bracketProduct`.

## The chart at zero and the half bracket

Since $\rho(e(0))=\exp(i(0))=1=\rho(1)$ and $\rho$ is injective, $e(0)=1$.
Write $c=b/2$, an additive bilinear map on $E$. Its image under $i$ is half
the commutator: $i(c(x,y))=\frac12(i(x)i(y)-i(y)i(x))$. The quadratic
product theorem `Tempered.exponentialProduct` gives a constant $D\geq 1$
such that, for all sufficiently small $r>0$, `QuadraticChart` holds for $e$,
$c$ and the pullbacks by $i$ of the balls of radii $r$, $Dr^2$ and
$D^2r^3$ (`chartBall`). The factorization theorem
`Tempered.exponentialFactor` gives a neighborhood $V$ of zero. If
$B=t_nL$ lies in $V$, every point of $B$ is $e(x)=e(r)e(s)$ with
$r,s\in B$, $qr=r$ and $qs=0$.

## The three balls at the scale of $t_n$

The private lemma `ExponentialCoordinates.balls` chooses the balls. Let
$C\geq 1$ bound the norm of $i$ on the compact set $S\cup\frac12L$ and put
$r=C\lVert t_n\rVert$. Then $r$ tends to zero from above, so the chart
property holds for the balls $M,P,J$ of radii $r,Dr^2,D^2r^3$ for all large
$n$. The private lemma `ExponentialCoordinates.small` states that, because
$i$ is an embedding, the points $x$ with $\lVert i(x)\rVert\leq
D'\lVert t_n\rVert$ eventually lie in any given neighborhood of zero, for a
fixed constant $D'$.

* $M$ contains $t_nS$ and $\frac12t_nL$. Hence every $x\in B$ is $y+y$ with
  $y=\frac12x\in M$. The embedding property shows that $M$ eventually lies
  in $L$. As a closed subset of a compact set, $M$ is compact.
* Let $x\in P$. Then $\frac12t_n^{-1}x$ has image of norm at most
  $\lVert\frac12\rVert DC^2\lVert t_n\rVert$ under $i$. So it eventually
  lies in $L$, and $x=y+y$ with $y=\frac12x\in B$.
* Let $x\in J$. Then $t_n^{-2}x$ has image of norm at most
  $D^2C^3\lVert t_n\rVert$, so it eventually lies in $W$. By the conductor
  hypothesis, $\alpha$ is trivial on $J$.

## Assembling the Whittaker coordinates

By `TwistedLattice.shrink`, the compact set $t_nL$ eventually lies in $V$.
Fix such a large $n$ and the data $U,Q,\chi,a,\alpha$ with their
hypotheses. The subgroup $B$ is open as the preimage of $L$ under
multiplication by $t_n^{-1}$. By linearity $q$ preserves $B$. In the
factorization from `Tempered.exponentialFactor`, the factor with $qr=r$
is conjugated into $U$ and the factor with $qs=0$ into $Q$. The two
character equations give $\chi(\mathrm{Ad}(a)e(r))^{-1}=\alpha(r)$ on the
first factor and $\alpha(s)=1$ on the second. With the duality condition,
the triviality of $\alpha$ on $J$ and the two halving properties, these
are the hypotheses of `Tempered.bracketProduct` for the data
$U,\chi,Q,a,e,B,M,R,P,J,b,c,q,\alpha$. It gives an open subgroup $K$ with
`WhittakerCoordinates U χ Q K a e B M R J b α`. The containment
$t_nS\subseteq M$ comes from the choice of $C$.
