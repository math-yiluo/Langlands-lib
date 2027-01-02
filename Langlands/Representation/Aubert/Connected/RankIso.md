# Gluing comparisons of rank endofunctors

Let $C$ be the category of finite-length smooth complex representations of the rational points, and write $j_t:C_t\to C$ for `rationalRankInclusion` at support size $t$. Suppose $F,E:C\to C$ are additive and their restrictions come with models $f_t,e_t:C_t\to C_t$ and specified natural isomorphisms
$$
h^F_t:j_t f_t\cong F j_t,\qquad h^E_t:j_t e_t\cong E j_t.
$$
Here composition is in mathematical order. `rankIsoEquiv` gives a bijection
$$
\operatorname{NatIso}(F,E)\simeq \prod_{t\in\mathbb N}\operatorname{NatIso}(f_t,e_t).
$$
There is no extra compatibility condition on these internal comparisons. This is useful for passing from a fixed support size to all finite lengths, as in the setting of Cheng–Kaletha, *arXiv:2607.10660v1*, proof of Proposition 3.8.3, pp. 42–43. For example `action_inclusion` supplies the required identification for the rational Aubert action via `eqToIso`.

The bijection is an internal consequence of `General.RationalRankGluing` and full faithfulness. Whiskering on the right by $j_t$ in Lean is fully faithful. This converts each internal comparison to a comparison in $C$ with source category $C_t$. Transport by $h^F_t$ and $h^E_t$, then apply `rationalGlueRankIsos`. In the reverse direction restrict, undo the transport and use the preimage under the fully faithful whiskering. `rationalRankNatTrans_ext` and `rationalGlueRankIsos_restrict` show these procedures are inverse.

For a family $b_t:f_t\cong e_t$, `rankIsoEquiv_glue` states that the global isomorphism restricted to $C_t$ is precisely the composite from $Fj_t$ through $(h^F_t)^{-1}$, $j_t b_t$ and $h^E_t$ to $Ej_t$.
