# The class factor in rational coordinates

Write $J$ for a commutative group with Frobenius $\phi$, $P$ for its
principal subgroup, $Z$ for the degree kernel and $\partial x=x/\phi(x)$,
with the hypotheses of `FrobeniusCentralizer`. A `FixedPresentation` gives
an injection $e:T\to J$ with image $\ker\partial$. The intended example is
diagonal extension of rational torus adeles. Set

$$
T^0=e^{-1}Z,\qquad R=e^{-1}P,\qquad
B=\ker\left(P/\partial P\longrightarrow J/\partial J\right).
$$

Choose $K\le T^0$ with finite $[T^0:RK]$ and finite $R\cap K$, and assume
$B$ finite. `rationalQuotient` uses $T^0$ as acting group, $R$ and $K$ as
its rational and compact subgroups, and $B$ as multiplicity space. Its
factor equals

$$
|B|\,\frac{[T^0:RK]}{|R\cap K|}.
$$

`factor_eq` identifies this factor with that of the lift group
$Z\cap\partial^{-1}P$ acting with principal subgroup $P$ and compact
subgroup $e(K)$. The latter presentation already accounts for the
multiplicity in its class index. Here compact is the designated subgroup
of the class quotient, and the comparison itself is group theoretic.

## Proof

The images of $T^0$ and $R$ are $J^0_{\rm fix}=Z\cap\ker\partial$ and
$P\cap J^0_{\rm fix}$ by the image of an inverse image and $P\le Z$.
Injectivity of $e$ preserves the relative index under simultaneous image
of both subgroups. It also identifies $R\cap K$ with $P\cap e(K)$, so their
cardinalities agree. These computations establish the two finiteness
conditions for the lift quotient. In the rational quotient the two
subgroups are viewed inside $T^0$, which preserves their relative class
index and the cardinality of their intersection. Substituting both
computations in `FrobeniusCentralizer.quotient_factor` proves the equality.
`factor_eq_of_map` allows the image compact subgroup to be supplied by an
equality, as for the product of local compact levels.
