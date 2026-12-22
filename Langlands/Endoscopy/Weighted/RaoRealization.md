# Realizing the moving chart by a Levi orbit and a compact average

`RaoRealizationStatement` applies the form of unipotent integration from
Arthur, *The local behaviour of weighted orbital integrals*, §5,
pp. 245–247, to the moving point of §6, pp. 250–251, in the setting of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195. It states a derived construction with
explicit geometric hypotheses. It does not prove the construction or
assert that those hypotheses hold for every group.

## Inputs

Use the notation of [parabolic measures](ParabolicComparison.md), with
ambient and Levi groups $G,M$, Hausdorff twisted spaces $X,Y$ and
inclusions $i:M\to G$, $j_M:Y\to X$. Both groups are Hausdorff and
second countable with Borel measurable spaces. The Levi group is locally
compact and its Haar measure is right invariant as well. Take a point
$p\in Y$ with full stabilizer $A$, corresponding to $H\le G$ via the
specified stabilizer isomorphism. Let $K,N$ be the ambient compact group
and radical. Use [unipotent data](RaoChart.md) $U$ with rational point
group $G_0$ a topological group and a moving orbit $P$ for $H$.

* Require $M=QL$ with $Q$ closed and $L$ compact with a Haar measure
  $dl$. Assume $i(L)\subseteq K$ normalizes $N$.
* A parameter $\xi:F^\alpha\to Y$ takes values in the orbit of $p$ on
  $U.O$. It satisfies [the matrix criterion](RaoCovariance.md) for the
  action of $Q$ and the polynomial $U.P$.
* A closed group embedding $j:G_0\to G$ centralizes $o\in X$. Require
  $j_M(\xi(x))=o\,j(U.\xi(x))$ for all $x$, including outside the open
  domain. The shifts $j(a(b))$ commute with $i(M)$ and $j$ induces the
  given measure preserving map $s$ from the radical of the unipotent data
  to $N$.
* Near the identity in general position require
  $P.p(b)=j(a(b))j_M(p)$ and $P.\delta(b)=d\,R.\mathrm{factor}(b)$.
  The character is locally constant, unitary and trivial on $N$. The
  test is locally constant and compactly supported.

## Result and origin

For some real $c>0$, replace the compact parameter by $L\times K$ with
measure $(c\,dl)\otimes dk$. `RaoData.withCompact` leaves the additive
coordinates and all other measures unchanged. It sets the test on the
new space to zero since [the moving chart](RaoPresentation.md) installs
the test from $P$ by `RaoModel.chart`.

The result gives a [Levi average](RaoQuotient.md) and a `RaoModel` for
this new parameter. Their compact maps have the values of the two
projections, the radical map is $s$, and the representatives $r$ are
measurable with $r(x)^{-1}p r(x)=\xi(x)$ almost everywhere for $U.\nu$.
The model uses $j,o,j_M(p),d$ as its embedding, origin, base and scalar.

The closed embedding in the unipotent data restricts at the identity of
the radical to a closed embedding of the additive parameter. The identity
for $j_M\xi$ therefore gives a closed embedding into $Y$, since $j_M$
itself is an embedding by the parabolic product condition. The matrix
criterion supplies relative invariance for [compact averaging](RaoOrbit.md),
which determines $r$ and the scale $c$. Equivariance of $j_M$ transports
the resulting orbit identity and the stabilizer condition into $X$.
