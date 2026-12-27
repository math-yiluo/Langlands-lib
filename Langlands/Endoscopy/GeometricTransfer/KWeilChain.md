# Finite Weil chains for real torus complexes

`Arrow.WeilChain` implements the finite sums in Kottwitz–Shelstad, *Foundations of twisted endoscopy*, Appendix A.3, pp. 129, 131, 133 and 135, for the real pairing relevant to Mœglin–Waldspurger I.2.3 and I.4.13. Let $p:N\to M$ be the character map. Use additive notation for the integral forms, with conjugation $\tau$ acting by precomposition. A chain has a degree-zero form $l$ on $M$ with $\tau l=-l$ and a finite family of coefficients $q$ on $N$ at Weil elements $w=zj^e$ with $e=0,1$. Repetitions can be retained since all three formulas are multiplicative in the coefficient. The differential condition is $l\circ p=\sum_w(w^{-1}q-q)$.

The fundamental cocycle for the section $1,j$ takes the value $-1$ on the pair of odd elements and $1$ elsewhere. Thus the geometric coordinates are $(-1)^l$ at conjugation and the product of `Term.image` in the target torus. Each image is
$$q(z^{-1})\,(\tau q)\bigl(((-1)^e)^{-1}\bar z^{-1}\bigr),$$
where $q(z)$ means the point $n\mapsto z^{q(n)}$. `Represents` allows a common geometric boundary. For a dual cycle $(c,d)$ the evaluation is $d(l)\prod_w c(w)^{-1}(q)$.

`compress` collects $t=\sum_{e=1}(-q)$ and $v=\prod_w(-q)(z)$. The differential becomes $t-\tau t$. Multiplying the two Galois contributions gives $(-1)^{\tau t}v\sigma(v)$ with $\sigma$ the action on points. The cocycle rule $c(zj)=c(z)c(j)$ and `contract_power` give the compressed evaluation term by term. `point_eq`, `represents_iff` and `eval_eq` establish the comparisons for the finite product.

Conversely `expandChain` puts $-t$ at $j$ and puts the negative dual basis forms at the complex units obtained by evaluating $v$ on the basis. `compress_expand` follows by integral basis expansion. Applying this to `exists_hypercycle` gives `exists_weilChain`. For each geometric cycle there is a single finite representative whose evaluation agrees with `Arrow.pairing` simultaneously for all dual cycles.
