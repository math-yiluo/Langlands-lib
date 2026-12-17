# Arithmetic purity through Weil realization

Let $X$ be separated of finite type over the finite field $k$, with $\ell$
invertible on $X$. The category `Db ℓ X.left` is the bounded constructible
category over $k$ used for middle perverse truncation. Let $R_X$ denote
`Langlands.Henniart.Laumon.weilRealization k ℓ X`. This functor takes a
complex on $X$ to a complex of Weil sheaves on the geometric fibre.
`ArithmeticPure ι w X K` means that $R_X K$ satisfies `WeilPure ι w`, using
the two weight bounds relative to the specified embedding $\iota$.

`ArithmeticWeightsStatement` gives the shift rule for all integers $n$.
The complex $K[n]$ has weight $w+n$ if and only if $K$ has weight $w$,
where both tests are for purity. For any proper $k$-map $f:X\to Y$ with
$Y$ also separated of finite type, $Rf_*$ preserves bounded constructibility
and there is a natural isomorphism

$$
R_Y\circ Rf_* \simeq Rf_*^{\mathrm{Weil}}\circ R_X.
$$

In particular $Rf_* K$ is pure of weight $w$ if $K$ is. The arithmetic
direct image is the restriction `push` of the ambient derived direct image.

This internal comparison uses the shift and compact direct image
isomorphisms in `Langlands.Correspondence.Laumon.WeilRealizationOperations`,
with the identity open immersion for the compactification of $f$, and
the proper comparison $Rf_!\simeq Rf_*$ in both categories. Purity then
uses `WeilWeightsStatement` in the target category of realization.
