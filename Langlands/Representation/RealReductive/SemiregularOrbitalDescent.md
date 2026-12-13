# Simultaneous descent at a semiregular element

`semiregularOrbitalDescent` proves `SemiregularOrbitalDescentStatement` by
applying `semiregularOrbitalDescentReduction` to three comparisons. The
key point is that the two Cartans share both the descended test and the
smooth part of the signed denominator.

* `cartanCentralizerDescent` descends a compactly supported Schwartz
  function to a single smooth compactly supported function $F$ on the
  ambient Lie algebra. The two regular orbital integrals near the common
  projection are computed using $F$ and two centralizer quotient measures.
* `rankOneCentralizerMeasure` compares these measures with the normalized
  rank-one orbit integrals. It gives a common linear embedding $j$ and
  nonzero factors $a,a'$ for the two Cartans.
* `cayleySignedDenominator` gives regularity for small parameters with
  $t\ne 0$ and expresses the signed denominators as $tD(Y,t^2)$ and
  $b|t|D(Y,-t^2)$, with $b\ne 0$ and a common smooth compactly supported $D$.

The reduction uses $K(Y)=Y-\operatorname{Im}\alpha(Y)T$ and
$q(x,z)=x^2-|z|^2$ to form the test
$$
\phi(Y,w)=aD(Y,q(w))F(K(Y)+j(w)).
$$
The support of $D$ bounds $Y$. Together with the compact support of $F$
and injectivity of $j$, this gives compact support of $\phi$.
On the two model orbits, $q$ is constant with values $t^2$ and $-t^2$,
respectively, so the factor involving $D$ pulls out of each integral.
Thus the first invariant integral is $t$ times the model integral at
$(t,0)$. Multiplying the second invariant integral by $c=a/(ba')$ gives
$|t|$ times the model integral at $(0,|t|)$ for the same $\phi$.
The measure and denominator comparisons fix $c$ independently of the
Schwartz function.
