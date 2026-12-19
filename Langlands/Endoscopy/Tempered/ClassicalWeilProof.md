# Cancellation in the classical calculation

`Langlands.Endoscopy.Tempered.classicalWeil` proves `ClassicalWeilStatement`.
The calculation follows AGIKMS, *Local intertwining relations and co-tempered
A-packets*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.5, pp. 190–195. Use the notation $w,G,E$ of the statement.

## Weil indices of diagonal forms

`CartanLines.diagonal_index` pulls a diagonal character back through the
supplied continuous additive equivalence. Invariance of the Weil index under
that change of coordinates (`weilIndex_comp_addEquiv`) and
`weilIndex_diagonal` evaluate it as a product of one-dimensional indices.
`CartanLines.weights_product` splits the finite product into blocks. Each
pair of hyperbolic lines contributes $w(1)w(-1)=1$ (`weilIndexOne_scale_neg`).
The direct sum on the endoscopic side gives a product of the two remaining
expressions.

## The epsilon value

For the epsilon expression, $w(1)/w(a)$ is the inverse of the normalized
Weil index, whose square is $(a,-1)_F$ (`normalizedWeilIndex_sq`). Both
possible signs are self-inverse; this is `CartanLines.epsilonValue_sq`. The
Steinberg relation at $2$ gives $(2,-1)_F=1$, so $(a/2,-1)_F=(a,-1)_F$
(`CartanLines.half_symbol`). Consequently the quotient $t(a)=w(a/2)/w(a)$ has
square one.

## Multiplicativity and cancellation

`product_formula` combines the two factors before comparing ranks. For
multiplicities $(r,s,c)$, cancellation of nonzero indices gives
$$
 G(C) E(C) = w(1)^{r+s+c} t(a)^c.
$$
For split and even orthogonal blocks $c=0$, and the exponent of $w(1)$ is
additive in each allowed splitting. This also treats empty factors. No use of
the orthogonal discriminant relation is needed in this calculation. For a
unitary block $r+s+c=n$ and $c=n\bmod 2$. Since $t(a)^2=1$, `unitary_formula`
replaces $t(a)^c$ by $t(a)^n$. Thus the product is multiplicative even when
both summands have odd dimension, the exceptional case on pp. 194–195.
`CartanLines.multiplicative` records
$G(C)E(C)=G(C_1)E(C_1)\,G(C_2)E(C_2)$ for every `Endoscopic` triple.

Finally all factors in the denominator are nonzero
(`CartanLines.gammaProduct_ne`, `CartanLines.epsilonProduct_ne`), so the
quotient is one.
