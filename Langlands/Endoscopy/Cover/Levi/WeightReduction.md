# From Weyl orbits to central weights

T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), p. 1280, Fact 6.1.7(2), with Lemma 6.1.6
on p. 1279 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Let $S$ be a maximal torus of the twisted Levi $M\subset G$ and
$K/F$ a splitting field of $S$. Write $t:Z\to S$ for the factorization
of the connected central torus and $f:S\to A$ for the map to the
abelianization. `LeviCentralTorusStatement` supplies $t$ and the splitting
of $Z$ over $K$. The complementary root datum $C$ uses the stability
witness of `LeviRootPartitionStatement`.

`LeviWeightReductionStatement` applies to any first orbit projection
$\pi:C\to D$ as in `LeviOrbitReductionStatement` and any weight datum
$E$ as in `LeviWeightDatumStatement`. It gives a signed equivariant
surjection $r:D\to E$ satisfying $r(\pi(\alpha))=t_K^*\alpha$ on
indices. Both $D$ and $E$ have labels on $A$. Thus `CoverDatum.IsReduction`
for the identity of $A$ expresses exactly (5.4.1). The additional clause
for $r\circ\pi$ gives the composite form of (5.5.1). For each nonzero
central weight $\beta$ the equations are

$$
 E(\beta)=\sum_{r(O)=\beta}D(O),\qquad
 f_K^*E(\beta)=\sum_{t_K^*\alpha=\beta,\ \alpha\in C}\alpha.
$$

Indeed, restriction is constant on the Weyl orbits, so the second sum
groups by orbits. Restricting further to $Z$ gives $n_\beta\beta$ by
`LeviWeightFibresStatement`, which determines the label on $A$ by the
isogeny from $Z$. All sums use indices, including distinct orbits with
the same label. These are the geometric identities underlying the cover
comparison in Fact 6.1.7.
