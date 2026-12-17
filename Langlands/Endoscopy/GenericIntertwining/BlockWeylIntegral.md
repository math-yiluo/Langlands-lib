# Block operators on the Weyl quotient

Let $N$ be the standard block radical, $N'$ the radical for the permuted
shape, and $w$ the signed representative in `BlockModels.weyl`. Put
$V=w^{-1}N'w$. Conjugation by $w^{-1}$ gives `quotientConj`, the homeomorphism

$$
 (wNw^{-1}\cap N')\backslash N' \longrightarrow (N\cap V)\backslash V,
 \qquad [y]\longmapsto[w^{-1}yw].
$$

The subgroup criterion `targetRadical_conj_iff` gives the target membership
test. The source test is the defining predicate of `movedRadical`. These
two tests give the homeomorphism by `ambientEquivQuotient`. Both quotients
have their Borel structures. The block measure on the right is
`inversionMeasure`, the pushforward of the product measure of the inversion
entries. `weylMeasure` is its pushforward along the inverse homeomorphism.
This specifies the normalization even before imposing Haar hypotheses.

`operator_realizes` assumes the unnormalized block integral formula
`IsIntertwiningIntegral`. Write the input as the image of a block section
$f$ using the source equivalence. At $g$, pull back the standard quotient
integrand at $w^{-1}g$ along `quotientConj`. The value on $[y]$ is

$$
 f\big((w^{-1}yw)(w^{-1}g)\big)=f(w^{-1}yg).
$$

The smooth weak change of variables along the measurable equivalence now
applies. By `BlockModels.operator_integral` the result is the value of the
transported operator at $w(w^{-1}g)=g$, in the original inducing space.
The conclusion includes convergence on every smooth dual test as well as
the representing vector. It presupposes convergence in the block model.

This derives the quotient formula used in the GL case from the two models
of the integral in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.7 p. 24 and §1.8 p. 27. The explicit transport uses
the block and Weyl conventions of the Library.
