# Descending a point through an affine chart

`fixedCoefficientDescent` proves `FixedCoefficientDescentStatement`.
`RingPoint.changeRing_comp` first records how composition of coefficient maps
acts on points. In particular, every point coming from $S$ is fixed since
$\sigma_i f=f$ for each $i$.

For the converse, `exists_affineOpenPoint` factors a $T$-point through a single
affine open. This uses locality of $T$. The lift is fixed by each $\sigma_i$
since change of coefficients commutes with the open immersion and the immersion
is injective on points. Evaluating at each affine coordinate now gives an
element fixed by all $\sigma_i$, hence in the range of $f$. The coordinate lift
`affinePointLift` over $S$ recovers the given point after changing coefficients
by `affinePointLift_changeRing` and composing with the open immersion.

For the square, an extension over $S$ yields an extension over $T$ by
commutativity. Conversely, suppose $q\in X(T)$ and $p\in X(F)$ agree in $X(E)$.
The image of $q$ in $X(E)$ is fixed by all $\tau_i$ since it comes from $p$.
Separatedness and reducedness of $T$ make $X(T)\to X(E)$ injective, so $q$
itself is fixed by each $\sigma_i$. Descend $q$ by the first result. Its image
in $X(F)$ agrees with $p$ after passage to $E$, hence already over $F$ by
the same injectivity theorem with reduced source ring $F$.
