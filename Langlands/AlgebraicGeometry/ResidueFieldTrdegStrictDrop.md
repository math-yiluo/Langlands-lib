# Strict residue transcendence degree drop at a nongeneric point

`residueFieldTrdeg_lt_of_ne_genericPoint` compares the residue field at a
nongeneric point of an integral scheme locally of finite type over a field
with the function field. The residue field has strictly smaller
transcendence degree over the base field.

The proof chooses a nonempty affine chart with coordinate domain `R` around
the point. The point corresponds to a nonzero prime `P` of `R`, because
the open immersion sends the generic point of the chart to the generic
point of the scheme. The coheight of `P` is the Krull dimension of `R/P`,
and the sum of its height and coheight is at most the Krull dimension of
`R`. Its positive height therefore gives a strict inequality of dimensions.
Noether normalization and the residue-field comparisons on the affine
chart identify the two finite dimensions with the respective
transcendence degrees.

The strict inequality is used in the orbit dimension argument of
[Milne, *A Proof of the Barsotti–Chevalley Theorem on Algebraic Groups*,
§4, Proposition 4.1](https://arxiv.org/abs/1311.6060v2).
