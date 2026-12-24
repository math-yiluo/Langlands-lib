# Weyl changes of valuation series

In the mixed families used in AGIKMS, Theorem 6.5.1, Steps 1 and 2,
the same map of underlying Levi spaces has to work for a family of
twists. `Series.WeylChange.ofEquiv` starts with a lift $w$, a fixed
equivalence from the transported untwisted representation to the
target representation, and equality of the characters after
conjugation by $w$. The equivalence therefore intertwines the
twisted representations as well. `ofEquiv_apply` and `ofEquiv_rep`
record the actual map and representative.

The conjugate parabolic is closed by conjugation. Its projection is
continuous by `projection_transport`, since both conjugations are
homeomorphisms. For the Iwasawa decomposition write $w=u t$ and
$w x=v s$ with $u,v$ in the target parabolic and $t,s$ in the
fixed compact subgroup. Then
$$
x=(w^{-1}v u^{-1}w)(t^{-1}s).
$$
This proves `pullback_iwasawa` even when the chosen representative
is outside the compact subgroup.

`Mixed.Valuations.change` applies this construction to valuation
series. Equality of the residue bases and of the ordered integer
vectors under conjugation implies equality of the exponential
twists by `twist_val`. The lemmas `change_apply`, `change_lift`,
`change_parabolic` and `change_radical` identify the inducing map,
representative and pulled-back subgroups. Determining the lift and
its effect on individual block characters and Levi representations
requires the corresponding block model.
