# Factorization and left translation in exponential coordinates

`Langlands.Endoscopy.Tempered.exponentialFactor` proves
[`ExponentialFactorStatement`](ExponentialFactorStatement.md). For the
compact open additive subgroup \(L\) and the continuous linear projection
\(q\) preserving it, one neighborhood \(V\) of zero in the chart source
works for every \(B=tL\subseteq V\), with \(t\in F^\times\). The theorem
compares the two sets \(e(x+B)\) and \(e(x)e(B)\) for every \(x\in V\).
For \(x\in B\) it also factors \(e(x)\) with the factor from the image of
\(q\) first and the factor from the kernel second.

## Differentiating the product

Write \(m(u,v)=e^{-1}(e(u)e(v))\) for `law` and \(E=\rho\circ e\).
Since \(e(0)=1\), continuity of the chart and multiplication keeps the
product inside the chart target near \((0,0)\). Thus \(m\) is continuous
there, \(m(0,0)=0\), and locally
\[
 e(m(u,v))=e(u)e(v),\qquad E(m(u,v))=E(u)E(v).
\]
On the source, \(E=\exp\circ i\). The positive radius theorem
`Langlands.HarmonicAnalysis.UnitConjugation.exponentialPositiveRadius`
and the strict derivative of the exponential at zero give \(DE(0)=i\).
Since \(E(0)=1\), the product rule gives the strict derivative
\((u,v)\mapsto i(u+v)\) for the right side of the second identity at
\((0,0)\). Now `HasStrictFDerivAt.of_comp_of_isEmbedding` uses the
topological embedding \(i\) to recover addition as the strict derivative
of \(m\). This argument uses only the homomorphism law for \(\rho\) and
its prescribed values on the chart.

## A bound independent of the scale

Choose \(r>0\) with the open ball of radius \(r\) about zero contained in
\(L\), and \(C\ge 0\) bounding the norms in \(L\) by compactness. Put
\(\varepsilon=r/(C+1)\). The lemma `tolerance` shows that if \(b\in tL\)
and \(\|a-b\|\le\varepsilon\|b\|\), then \(a\in tL\). Indeed,
\[
 \|t^{-1}(a-b)\|\le\varepsilon\|t^{-1}b\|
 \le\varepsilon C<r.
\]
Adding \(t^{-1}b\in L\) proves the claim by the definition of
`scaledSubgroup`.

## Ordered factors

The map \(f(z)=m(qz,z-qz)\) fixes zero and has strict derivative the
identity there. Completeness of \(Y\) allows the inverse function theorem
to give a local inverse \(g\) fixing zero with the same strict derivative.
On a neighborhood of zero we have \(f(g(x))=x\), the chart product
identity holds at \((qg(x),g(x)-qg(x))\), and
\(\|g(x)-x\|\le\varepsilon\|x\|\). For \(B\) contained in this
neighborhood and \(x\in B\), the bound gives \(g(x)\in B\). Linearity
and \(q(L)\subseteq L\) imply \(q(B)\subseteq B\). Thus
\(r'=qg(x)\) and \(s=g(x)-r'\) both lie in \(B\). Idempotence gives
\(q(r')=r'\) and \(q(s)=0\), and the product identity yields
\(e(x)=e(r')e(s)\).

## Both coset inclusions

Choose a neighborhood \(S\) of zero on which the chart product identity
holds for pairs in \(S\times S\) and strict differentiation gives
\[
 \|m(u,v)-m(u,w)-(v-w)\|\le\varepsilon\|v-w\|
 \qquad(u,v,w\in S).
\]
Here the difference of the input pairs is \((0,v-w)\), whose product
norm is \(\|v-w\|\). The bound above puts \(m(u,v)-m(u,w)\) in \(B\)
whenever \(v-w\in B\).

Shrink to a neighborhood inside \(S\) and the chart source so that for
\(x,y\) in it, \(x+y\) belongs to both sets and \(e(x)^{-1}\) lies in the
chart target with coordinate \(u=e^{-1}(e(x)^{-1})\in S\). This is
possible by continuity of addition, inversion and the chart maps.
For \(B\) inside this smaller neighborhood and \(y\in B\), two applications
of the difference estimate give the equality.

* Since \(m(u,x)=0\), we get \(m(u,x+y)\in B\). Multiplying its chart
  image on the left by \(e(x)\) gives \(e(x+y)\).
* Since \(m(x,0)=x\), we get \(m(x,y)-x\in B\). Thus \(e(x)e(y)\) is the
  chart image of a point of \(x+B\).

Intersecting this neighborhood with the one for the ordered factors gives
\(V\) before any choice of \(t\).
