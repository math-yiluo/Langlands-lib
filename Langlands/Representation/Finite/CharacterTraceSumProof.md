# Proof of the weighted character trace identities

`Langlands.FiniteCharacter.characterTraceSum` proves
`Langlands.FiniteCharacter.CharacterTraceSumStatement`. For a finite
group $G$ and a finite family of finite-dimensional representations over
a field of characteristic zero, the twisted sum is

$$
 T_n(g)=\sum_i c_i\operatorname{tr}\bigl(\rho_i(g^{-1})F_i^n\bigr).
$$

The automorphisms $F_i$ all intertwine the respective actions with their
transforms under the same group automorphism $\sigma$. For a commutative
component group the intended operators are pullback by $g$ for $\rho_i(g)$
and geometric Frobenius for $F_i$. The coefficient $\chi(g)$ therefore
pairs with the operator at $g^{-1}$ in the character average.

For $\chi\circ\sigma=\chi$, `powerTraceSum_restrict` applies
`trace_restrict_pow` to each member of the family. Distribute the weights
and the inverse group order, exchange the two finite sums, and use
cyclicity of trace to move $\rho_i(g^{-1})$ to the left of $F_i^n$.
This gives `twistedTraceSum` inside the character average.
`alternatingTraceSum_restrict` specializes the weights to $(-1)^{d_i}$.

For the second assertion, `pow_intertwines` proves by induction that
$F_i^n\rho_i(h)=\rho_i(\sigma^n h)F_i^n$. Thus the operator for
$\sigma^n(h)g h^{-1}$ in the twisted trace equals

$$
 \rho_i(h)\,\rho_i(g^{-1}) F_i^n\,\rho_i(h^{-1}).
$$

Cycling factors in each trace cancels the outside pair. This proves
`twistedTraceSum_conjugate`. If $G$ is commutative, substituting $h^{-1}$
also gives invariance under $g\mapsto h g (\sigma^n h)^{-1}$ in
`twistedTraceSum_change`.

Write $S=\sum_g\chi(g)T_n(g)$. If $\sigma^n$ moves $\chi$, choose $h$
with $\chi(\sigma^n h)\ne\chi(h)$.
In `sum_eq_zero_of_moved`, reindex the sum in $\chi(h)S$ by the bijection
$g\mapsto\sigma^n(h)g h^{-1}$. Multiplicativity of $\chi$ and the preceding
invariance give $\chi(h)S=\chi(\sigma^n h)S$. The difference of these
scalars is nonzero in the field, so $S=0$. This argument needs no
restriction of $F_i$ to the character space.
