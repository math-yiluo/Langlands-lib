# Bounding a translate by a Galois norm

`boundedNorm` proves `BoundedNormStatement`. Write $n=|\operatorname{Gal}(L/F)|$.
The closed diagonalizable subgroup gives a strong grading by
`isStrong_ofTranslation`. Apply `boundedTranslation` with exponent $n$.
The hypotheses on sequences follow from `boundedSequences_properties`,
using discreteness for divisibility modulo bounded units. This yields a
character $s$ such that translation by $s^n$ gives bounded values.

Write $S=L^{\mathbb N}$. The splitting gives a group isomorphism
$b\colon\operatorname{Hom}(M,S^\times)\to J(S)$ (`splitEquiv`).
`pull_translation` checks compatibility with the map to $G$ using the
pullback defining base change. The bounded sequences form an $L$-subalgebra,
so `affineValues` makes boundedness equivalent on both sides of the change
of base (`translate_iff`).

For $\sigma\in\operatorname{Gal}(L/F)$ put
$t_\sigma=b^{-1}(\sigma(b(s)))$. Conjugation acts on the coefficients of
the point of $J$ over $R$, so this formula works for any chosen splitting.
The extension of $g$ is fixed under conjugation since $g$ comes from
$F^{\mathbb N}$. Thus translating by $t_\sigma^n$ gives bounded values
by the image formula in `affineValues` and the hypothesis that $\sigma$
preserves bounded sequences.

Apply `boundedProduct` to the $t_\sigma$, using closure under $n$-th roots
from `boundedSequences_properties`. The translate by
$b(\prod_\sigma t_\sigma)$ is bounded. This point of $J$ is fixed because
left multiplication permutes the Galois group (`product_fixed`). The
product is computed in the commutative character group. Every coordinate
of the fixed point lies termwise in the image of $F$ by
`IsGalois.mem_range_algebraMap_iff_fixed`, and the lifting criterion in
`affineValues` descends the point to $J(F^{\mathbb N})$. Finally the image
formula for coordinate values and reflection of bounds along $F\to L$
give the desired bound over $F$.
