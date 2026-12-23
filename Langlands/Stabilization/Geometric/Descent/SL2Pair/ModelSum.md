# Evaluation of the rational sum at the quarter turn and shear

For Arthur, *A stable trace formula II*, §1, (1.4), take the product over
$\mathbb Q$ with trivial central data and the orbital label of the quarter
turn paired with the shear. Use the [representatives](RotationFibre.md)
$x_d$ on its rational fibre $I$. With $A(x_d)$ the rational component
group of the centralizer, `quarterTurnSum` takes the form

$$
\sum_{d\in I} i(x_d)\,|A(x_d)|^{-1} f(d).
$$

The function $f$ gives the inner sums before division by the component
order. By the support calculation only the quarter-turn class $d_0$
contributes, and its component order is one by the centralizer hypothesis.
Thus `quarterTurnSum_eq` gives $f(d_0)$ for every $f$.

Assume conjugation compatibility on the local model, ordinary germ
transport, and its basis property on the ambient block. `modelInnerSum`
uses the inverse [Jordan label correspondence](ModelLabels.md) to select
the unipotent coordinate and sums a coefficient function over its orbit.
Under the [orbital normalization](ModelGerms.md) at the ratio of the two
measures, the selected coordinate is the shear. Connectedness of the local
centralizers makes the orbit a singleton. `modelInnerSum_eq` thus gives
the coefficient at `modelIndex`.

`quarterTurnSum_shear` combines these evaluations whenever the inner sum
at $d_0$ has this form. In `quarterTurnSum_comparison`, take two such
functions for the endoscopic and invariant elliptic coefficients on the
model. Assuming the induction hypothesis on a family containing this
[strictly smaller case](ModelInduction.md), their sums agree. This
comparison concerns the right sides of descent. Identifying them with
the ambient coefficients requires the two coefficient descent identities.
