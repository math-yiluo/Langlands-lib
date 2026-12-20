# Twisted descent from two strict derivatives on a slice

`TwistedSliceStatement` gives an ultrametric sufficient condition for the
pushforward and fiber formulas modeled on Varma, *On descent and the generic
packet conjecture*, Lemma 3.5, Theorem 4.5 and Proposition 4.8(a), especially
§4.3, pp. 130–131. The first group variable is inverted relative to Varma.
The two maps below encode the source and the base with its fiber coordinate.
Their differential comparison plays the role of the comparison of top forms.

Let $G,H$ be second countable locally compact totally disconnected Hausdorff
groups with bi-invariant Haar measures $\mu,\nu$. Let $\theta$ be a continuous
involutive automorphism of $G$, and $\iota:H\to G$ a continuous injective
homomorphism onto the full fixed group. Use a conjugation-invariant clopen
$V\subset H$ and the spectral hypothesis of `TwistedSeparationStatement`.
In a faithful matrix representation of $G$ over the nontrivially normed field
$F$, the characteristic roots $z$ of $\iota(m)$ for $m\in V$ satisfy
$\lVert z-1\rVert<\lVert 2\rVert$ in the chosen algebraically closed
ultrametric extension.

Use proper ultrametric normed $F$-spaces $S,T$ and a Borel additive Haar
measure on $S\times T$. Fix a chart $e$ from that space to $G\times H$
centered at the identity, carrying additive Haar volume near zero to
$\mu\otimes\nu$ as in `ChartDensity`. Fix $\delta>0$.

For each $m\in V$ choose $c:S\to G\times H$ with $c(0)=(1,m)$ and
$b:T\to H$ with $b(0)=1$. Write $(x,y)=c(s)$ and $k=b(t)$. The two maps are

$$
  u(s,t)=(x\iota(k), k^{-1} y k),\qquad
  v(s,t)=(x\iota(y)\theta(x)^{-1}, k).
$$

Assume each is continuous at zero. In the coordinates
$e^{-1}(u(0)^{-1}u(-))$ and $e^{-1}(v(0)^{-1}v(-))$ assume invertible
strict derivatives $A,B$ at zero, as in `LeftDerivative`. Their additive
Haar characters must satisfy $\delta\Delta(A)=\Delta(B)$.

Then there is a bilinear tensor pushforward $P$ with `IsTwistedPush` and
`TwistedFibers` for the same $\delta$. In particular, for $m\in V$,

$$
 P(a,d)(g\iota(m)\theta(g)^{-1})
 =\delta^{-1}\int_H a(g\iota(j)) d(j^{-1}m j)\,d\nu(j).
$$

The differential and density assumptions are explicit. This criterion does
not assert the existence of such data for each classical group or identify
$\delta$ with the twisting discriminant. Its pointwise conclusion on all of
$V$ requires the differential comparison at every $m\in V$.
