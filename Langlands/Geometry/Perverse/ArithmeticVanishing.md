# Arithmetic maps on the geometric fibre

Let $X$ be separated of finite type over a finite field $k$, and let
$\ell$ differ from its characteristic. Put $\bar X=X\times_k\bar k$
and let $p:\bar X\to X$ be the projection. Use the constructible
category `Db ℓ X.left` and the Weil realization $R$ of
`Langlands.Correspondence.Laumon.FourierRealization`.

For $\iota:\overline{\mathbf Q}_\ell\hookrightarrow\mathbf C$ and real
$w$, `ArithmeticWeightLE` tests the upper bound $w$ on $RK$.
`ArithmeticWeightGE` tests the upper bound $-w$ on its Verdier dual.
Their conjunction is the definition of `ArithmeticPure` at $w$.

`Langlands.Geometry.Perverse.ArithmeticVanishingStatement` gives
a natural isomorphism
$$
 E\,U R \simeq j\,p^*,
$$
where $U$ forgets the Weil structure, $E$ is the derived coefficient
equivalence from adic sheaves to condensed modules on $\bar X$, and
$j$ includes the constructible category into the ambient derived
category. For any arithmetic map $f$ one has $p^*f=0$ if and only if
$U(Rf)=0$.

If $K$ has upper bound $v$ and $M$ has lower bound $w$, then every
arithmetic map $K\to M[i]$ pulls back to zero for $v<w+i$.
This is the geometric image conclusion of the weight argument in
BBD, *Faisceaux pervers* (1982), Proposition 5.1.15(iii), printed
p. 129, with the gap written explicitly. The comparison specifies how
that conclusion for Weil maps applies in the condensed arithmetic
category. The assertion leaves open the value of the arithmetic map
itself.
