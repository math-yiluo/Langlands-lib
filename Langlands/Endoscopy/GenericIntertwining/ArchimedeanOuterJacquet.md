# The second chart in the determinant minus one comparison

In AGIKMS v3, Theorem 1.8.1, p. 27 and Lemma 2.1.4, p. 36, a representative outside the special orthogonal group contributes $L(\epsilon)$ on the source. Factor it as $i(v)\epsilon$ with $v$ in the special orthogonal group $H$ and $i:H\hookrightarrow G$ the inclusion. The connected map for $v$ starts from the parabolic $S=\epsilon P\epsilon^{-1}$ with the transported inducing action and exponent. Its target uses the composite transport. Here `w` denotes the lift of $v$.

For $F(g)=f(g^{-1})$, the operation $L(\epsilon)$ gives $F(g\epsilon)$. Restriction to $H$ after this operation is `translated`, which `translated_eq` computes as the other chart precomposed with conjugation by $\epsilon$. This explains two features of the Jacquet functional.

* `left_integral` evaluates $F$ at $i(n)^{-1}i(w_0)\epsilon$ in the original unipotent measure and retains the inverse character.
* `left_analytic` uses flatness on the second chart alone. Conjugation preserves the maximal compact, so the translated restriction is flat in the connected induction.

These results assume `Continues` for the transported Jacquet data. Given a full map $N$ whose identity restriction is the connected map $T$ applied to `translated`, `exceptional` deduces
$$
  \Omega^w_{\mathrm{full}}\circ N = \Omega^\epsilon_{\mathrm{full}}\circ L(\epsilon)
$$
from the ordinary connected equation. Both full functionals use `Component.pull`. When the parabolic has no second component, `translated_onto` realizes every test section on $S$ using inverse transport and gluing with zero in the identity chart. Testing on these sections proves the reverse implication in `exceptional_iff`. `liftOuter_iff` specializes to the actual chartwise lift with both charts independent, whose restriction is given by `res_liftOuter`. Identification with a particular normalized integral still requires the connected normalization and the corresponding operator realization.
