# The two actions in the orbit calculation of the Tits factor

`LeviOrbitFactorStatement` isolates the sums in Kaletha, *On L-embeddings
and double covers of tori over local fields*, Amer. J. Math. **148** (2026),
§2 p. 1235, Definition 3.3.2 p. 1242, Lemma 6.1.1(4) p. 1278,
Fact 6.1.7(1) p. 1280, Lemma 6.2.1 p. 1281 and the proof of Lemma 6.4.3
pp. 1283–1284. The source is `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

Write `D` for the full datum on $S$, partitioned into `A` and `B` via
`IsPartition`. The geometric example has $A=R(S,M)$, $D=R(S,G)$
and $B$ the complementary roots. Take $f:S\to T$ and a reduction
$\pi:B\to Q$ to a cover datum on $T$. In the example $T=M_{\rm ab}$
and $Q$ indexes the Levi Weyl orbits. The equation `IsReduction` means
that the pullback under $f_K$ of each label of $Q$ is the sum of the
labels in its fibre. For a gauge $p$ on $D$ restricting to $a$ on $A$
and constant on the fibres of $\pi$ in $B$, the statement gives the
unique gauge $c$ on $Q$ inducing the restriction to $B$.

`CoverDatum.titsExponent` sums the labels at the indices with signs
$+,-,+$ under $1,u,v$. In `galoisExponent`, the permutations are the
actions of $\sigma^{-1}$ and $(\sigma\tau)^{-1}$ on the given datum.
For this action the statement gives

$$\lambda_D = \lambda_A + f_K^*\lambda_Q,\qquad
  t_D = t_A\,\widehat f(t_Q).$$

Here `titsValue` gives the factors, `Data.torusDualMap` precomposes
with the map on cocharacters, and every index contributes separately,
even when labels coincide.

For the based action of the Levi in §6.2 the statement uses the exact
sign conditions needed. The first permutation $u$ preserves positivity
on $A$, and on $B$ both permutations give the same signs as in the
Galois calculation. The first condition excludes the entire Levi part.
The other two retain the same full fibres over $Q$. Thus the exponent
is $f_K^*\lambda_Q$ and evaluation at $-1$ is $\widehat f(t_Q)$.
This applies to any permutations satisfying those conditions, including
when the internal action on $A$ differs from the action of the given
torus. The statement makes sense over any field extension and permits
empty summands. The geometric partition, the sign conditions for the
pinned action and the identification of the image with the connected
centre are separate inputs to the application.
