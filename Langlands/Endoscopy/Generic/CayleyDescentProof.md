# Twisted pushforward and fiber identities in Cayley coordinates

`cayleyDescent` proves `CayleyDescentStatement`. Apply `cayleyAddition`
first to $\rho,i$ and the given left inverse $p$. For the second chart use
$\rho\circ\iota$ and $y\mapsto i(0,y)$ with left inverse the second
projection of $p$. The two Cayley equations thus give both `ChartAddition`
conditions. By `productDensity` a single additive Haar measure on
$(M\times T)\times T$ matches $\mu\otimes\nu$ locally in $e\times b$.

For each $m\in V$ use the slice $c(x,y)=(e(x,0),m b(y))$ and the chart
$b$ for the fiber parameter. Their values at zero are $(1,m)$ and $1$.
Choose the linear maps $C,L$ given by the conjugation hypotheses at $m$.
Using these actions and the product-reversing map $\sigma$, `cayleySlice`
gives the invertible strict derivatives $P,Q$ of `sliceSource` and
`sliceTarget` in left translated coordinates. Their additive Haar characters
satisfy

$$\Delta(Q)=\Delta(C)\Delta(P)=\delta\Delta(P).$$

The second equality uses the assumed common value of the moving character.
The root bound for the faithful matrix representation $r$ supplies the
spectral separation used in `twistedSlice`.

With the two-sided Haar measures, fixed subgroup hypothesis and clopen
conjugation-invariant $V$, `twistedSlice` now yields a bilinear pushforward
$R$ for $q(g,m)=g\iota(m)\theta(g)^{-1}$. Pairing $R(u,v)$ with a test on
$G$ integrates the pulled-back test against $u(g)v(m)$ on $G\times V$.
Its support lies in $q(\operatorname{supp} u\times(\operatorname{supp} v\cap V))$,
and at every $g\in G$ and $m\in V$ the fiber formula is

$$R(u,v)(q(g,m))=\delta^{-1}\int_H u(g\iota(j))v(j^{-1}mj)\,d\nu(j).$$
