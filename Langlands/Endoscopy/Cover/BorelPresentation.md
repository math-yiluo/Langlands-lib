# The presentation attached to a rational Borel pair

`BorelPresentationStatement` separates the algebraic inputs to Kaletha's
Lemma 2.3.2 from the construction of the topological extension. Its source
is T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§2.3, Lemma 2.3.2 and Construction 2.3.3, pp. 21–22.

Let $k$ be a second countable locally compact Hausdorff field with continuous
ring operations. A quasi-split connected reductive $M$ admits a choice of
maximal torus $T$ in a rational Borel and simply connected derived cover
$C$. Write $U$ for the full preimage of $T$ in $C$, with maps $i:U\to C$ and
$d:U\to T$, and $p:C\to M$ and $j:T\to M$ for the structure maps.
For each admissible choice the following two inputs concern rational points.

* `HasRationalFactorization` says that every point of $M(k)$ has the form
  $p(c)j(t)$. This is the surjectivity step for which Kaletha uses that $U$
  is induced.
* `IsTorusConjugation` specifies a jointly continuous action $\alpha$ of
  $T(k)$ on $C(k)$ lifting conjugation via $j$. It fixes $i(U(k))$ pointwise,
  and $\alpha(d(u))$ is conjugation by $i(u)$.

Under these hypotheses the product topology on $H=C(k)\rtimes_\alpha T(k)$
makes it a locally compact Hausdorff topological group. The sequence

$$1\longrightarrow U(k)\xrightarrow{u\mapsto(i(u),d(u)^{-1})}
 H\xrightarrow{(c,t)\mapsto p(c)j(t)} M(k)\longrightarrow1$$

is topologically exact. The presentation uses projection to $T(k)$ and
its standard section, and the map $c\mapsto(c,1)$ identifies $C(k)$
topologically with the kernel of that projection. The conclusion includes
`QuasiSplitAt` for this presentation over every specified separable closure.
It gives both central covers with the lifts from $C(k)$ and finite pushouts
under the ordinary torus correspondence, naturality and bounded cochain
lifting hypotheses stated there.
