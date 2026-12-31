# Product of orbital values throughout a semisimple class

`OrbitalMeasureProductStatement` isolates the orbital integral comparison used in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Corollary 7.3 on p. 387, Proposition 8.2 on pp. 390–391 and §§9.2–9.3 on pp. 392–393. Its normalization uses an explicit volume comparison for the centralizers.

Let $F$ be a number field, $G$ affine and locally of finite type, and $r$ a `SemisimpleDatum`. Thus the inner forms $J,G$ are connected reductive with represented derived groups, the target derived group is simply connected, and the section in $J$ has represented connected reductive centralizer and represented centralizer in the derived group. Use the canonical point topologies and assume right invariance of the adelic Haar measure.

An `OrbitMeasureSystem` fixes an adelic point $x$ in the transported class, a finite level $S$, and open subgroups $U_v$ with `AdelicHaarFactors` $N$. These give local Haar measures, uniform integrality, openness of the away unit sets and compactness and volume one of $U_v$ off $S$. Use $s>0$ times adelic Haar measure. Take conjugation-compatible families of right invariant centralizer Haar measures and compatible quotient measures on the adelic locus and on the local matching loci (`PlaceOrbitMeasures`). Outside $S$ require $x_v\in U_v$, conjugacy under $U_v$ of every matching integral point to $x_v$, and volume one for $U_v$ intersected with its centralizer.

`CentralizerBoxNormalization` concerns each adelic point $z$ of the class equal to $x$ outside $S$, with matching components. In the splitting into $S$ and its complement require a right invariant Haar measure on the away centralizer giving its unit subgroup volume one. Require one measurable box in the centralizers at $S$ of positive finite product volume whose product with the away unit subgroup has adelic centralizer volume equal to that product volume times $s$ times `N.scalar`. The box may depend on $z$.

Let $f_v$ be compactly supported complex functions at $S$ and the indicators of $U_v$ elsewhere. Let $\varphi$ be their adelic product in the sense of `IsAdelicFactorization`. Then $O_v=$ `placeOrbitalValue` for $f_v$ has finite support contained in the matching classes. Off $S$ it is the delta function at the ordinary class of $x_v$. For any representatives of the adelic classes $b$ the orbital values $P(b)$ of $\varphi$ have finite support and satisfy
$$
P(b)=\prod_v O_v(b_v),\qquad b_v=\mathrm{classAt}(b,v),
$$
with only finitely many factors different from one. This formulation uses the quotient integrals as defined in Lean and makes no additional integrability assertion.
