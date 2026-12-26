# Comparing two maps by their central difference

The theorem `zTwist` proves [ZTwistStatement](ZTwist.md) by computing the ratio of two embeddings and reversing the construction.

## The difference

Given $f,g$ over $W$, the element $y=g(x)f(x)^{-1}$ lies in the upstairs dual group. For $h$ in the old dual group, $x^{-1}hx$ again belongs to that group. Evaluating the agreement of the two embeddings there yields

$$
 g(x)^{-1} i(h)g(x)=f(x)^{-1} i(h)f(x).
$$

Thus $y$ commutes with the old dual group. It also commutes with the new centre, and the two generate the entire upstairs dual group. Hence $y$ lies in the new centre (`difference_mem`). For lifts $x,x'$ of the same Weil element the two embeddings agree at $(x')^{-1}x$, which gives equal ratios (`difference_fiber`).

Using a continuous section of the endoscopic extension, take the preimage of this ratio under the closed embedding $j$ of the new centre. Injectivity gives uniqueness and the embedding property gives continuity of the resulting function $\nu$. Multiplying the equations for lifts of $w,v$ and using [conjugation on the new centre](ZParameterProof.md) gives $\nu(wv)=\nu(w)w(\nu(v))$. The change of the parameter is then the restriction formula of `zParameter`.

## Reversing the construction

Starting with a continuous cocycle, `twist_exists` checks multiplicativity of $j(\nu(p(x)))f(x)$ using the same conjugation identity. This is a continuous map over $W$. Preservation of the identity forces $j(\nu(1))=1$, so the new map still restricts to $i$ on the old dual group. Its values are prescribed, which gives uniqueness.
