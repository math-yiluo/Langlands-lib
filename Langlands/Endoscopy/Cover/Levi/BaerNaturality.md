# Pulling back a signed partition

`Langlands.Endoscopy.Cover.BaerNaturalityStatement` is the compatibility
of the Baer sum in Kaletha, *On L-embeddings and double covers of tori over
local fields*, Amer. J. Math. 148 (2026), Remark 6.4.6 p. 1285, with the
tuple maps from Remark 3.1.3 p. 1238, Definition 5.1.1 and Fact 5.1.2(1)
p. 1258, Example 5.1.3 and Construction 5.1.5 p. 1259, and the bijective
case of (5.5.1) p. 1274. Source `kaletha-tori-double-covers-2026`,
SHA-256 `7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

Let $f:S\to T$ be a torus morphism and $D,E$ data over a common finite
Galois normed extension of a locally compact nontrivially normed field.
An injective `AdmissibleSet.Reduction` is an equivariant signed bijection
$\pi:R_S\to R_T$. This direction agrees with (5.5.1). In Example 5.1.3
the index map goes the other way, so $\pi$ is the inverse of that map.
Each fibre is a singleton, and the statement identifies `IsReduction`
with `PullsLabels`, the equality $f_K^*\bar{\pi(a)}=\bar a$ for every
index. Labels are allowed to repeat.

With this equality and `IsDoubleCover` on both sides, there is a unique
cartesian `BaerTransport`. Its continuous homomorphism lies over the map
`baerPoints f` of actual rational points, fixes signs, and acts on tuples by

$$ (z,t,x)\longmapsto (z,f(t),y),\qquad y_{\pi(a)}=x_a. $$

The tuple law specifies the lift in the presence of the ambiguity of
Fact 5.1.2(2) on p. 1259. `Cartesian` requires a multiplicative
homeomorphism $D_\pm\to E_\pm\times_{T(F)} S(F)$ with coordinates the
lift and the projection. For a label-preserving reindexing over the
identity, the statement also supplies a multiplicative homeomorphism to
$E_\pm$ itself. For fixed indices and pulled back labels this specializes
to Construction 5.1.5. The inputs to this comparison are independent of
characteristic. In characteristic zero `doubleCover` supplies them for a
common splitting field.

Finally let $a,b,d$ be tuple transports over the same torus morphism for
the two summands and their union. Assume the index maps intertwine the
two partitions on each summand. For the two `BaerComparison` objects
$c,c'$ the statement asserts continuity of `GroupTheory.baerSumMap`
induced by $a,b$ with identity on the signs, and the equality

$$d\circ c=c'\circ\mathrm{baerSumMap}(a,b).$$

On a class represented by a pair the assertion follows from identical
coordinates after transport and joining, including the product of the two
signs. This last comparison only uses the tuple laws of the given maps.
It does not require a lift formula for reductions with larger fibres or
an assertion about the dual groups.
