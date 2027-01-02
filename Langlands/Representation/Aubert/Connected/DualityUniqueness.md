# Characterization by induction comparisons on connected support strata

`Connected.RationalDualityUniquenessStatement` concerns the category $C$
of finite-length smooth complex representations of the rational points of a
connected reductive group over a nonarchimedean local field. Fix a maximal
split torus, a generic cocharacter and an order on the simple roots. Write
$J_t$ for `rationalRankInclusion` at support size $t$ and $I_t$ for the
finite sum `inductionSum` of normalized inductions from the corresponding
Levi family. The sum includes all the standard charts at that size.

The criterion applies to each of the following functors $H$.

* Take $H=A:C\to C$ to be `rationalAubertAction`.
* Given the regular Ext finite-length witness, take $H=B^{\mathrm{rightOp}}:
  C\to C^{\mathrm{op}}$ for `rationalBernsteinAction` $B$. This convention
  makes the contravariant functor covariant into the opposite category.

Let $F$ have the same source and target as $H$, be additive and preserve
finite colimits. For each $t$ prescribe a natural isomorphism
$\gamma_t:FJ_t I_t\simeq HJ_t I_t$, writing composition right to left.
There exists a unique isomorphism $F\simeq H$ restricting to these precise
comparisons if and only if, for every $t$ and every morphism
$f:I_t X\to I_t Y$ in the rank category,
$$
  H(J_t f)\circ\gamma_{t,X}=\gamma_{t,Y}\circ F(J_t f).
$$
This is `NaturalOnImage`. Naturality in the Levi family tests only maps
$I_t g$. The displayed condition includes all intertwiners between
induced objects. Uniqueness is relative to the given $\gamma_t$. Neither
the choice of those comparisons nor their compatibility follows from an
objectwise description of the two functors.

## Origin

This refines the lifting argument for the uniqueness assertions of
Cheng–Kaletha, *The Aubert and Bernstein involutions for disconnected
groups*, `cheng-kaletha-2607-10660-v1`,
`Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`,
folder SHA-256 `9894e267e32987bc2be0464b3fb1352ee163640ea3d9f6cb74d2898d2675ecea`,
PDF SHA-256 `4de66d85603dd8067815598b34f7d12ba3eef8fca6a8c120605c298e23b82d99`,
§2.6 pp. 12–14 and §3.8 pp. 42–44. Here the criterion specializes
`RankDescentStatement` to `secondSum` and the two connected dualities.
The statement makes no assertion for a disconnected extension.
