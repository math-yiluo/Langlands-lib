# The normalizer of the ordinary torus in the twisted sign centralizer

`Langlands.Endoscopy.Real.realEllipticOddWeyl` proves
[`RealEllipticOddWeylStatement`](RealEllipticOddWeylStatement.md).
The setting is the pinned outer action on the even special orthogonal group
in [AGIKMS, Appendix E.1, pp. 195–197](https://arxiv.org/abs/2410.13504v3).
The Weyl quotient in [Kaletha–Mezo, §6.10, Lemma 6.10.1, p. 73](https://arxiv.org/abs/2605.06922v1)
motivates the comparison. The proof below computes the action in the
Library's coordinates for the dual centralizer. The parametrization of
stable classes and the character identity lie outside this calculation.

Write $T(a)$ for `ordinary a`. It acts on ordinary pair $i$ by the two
multipliers $a_i,a_i^{-1}$ and fixes the distinguished last pair. Put
$e_0(z)=z$ and $e_1(z)=z^{-1}$. A signed order $w=(\sigma,c)$ has pullback
$(w^*a)_i=e_{c_i}(a_{\sigma(i)})$. The convention in `Induces` is
$gT(w^*a)=T(a)g$.

## Recovering the action

By `connectedComponentIn_subset`, every element of `neutral r` comes from a
complex linear isometry $g$ in `centralizer r`. Assume `Normalizes g`, so
for each $a$ there is some $b$ with $gT(a)=T(b)g$.

For each $i$, `image_weight` takes the first coordinate vector $x$ of
ordinary pair $i$ and sets $y=gx$. By `EllipticOddRoots.scale_line`,
$T(b)y=a_i y$ for every such pair of tuples. Some ordinary projection
$y_j$ is nonzero. Indeed, if $y$ were supported on the last pair, choosing
all $a_i=2$ would give $2y=y$, contradicting injectivity of $g$.

The twist acts on $x$ by $r_i$ by `EllipticOddRoots.twist_line`. As $g$
commutes with the twist, projection onto pair $j$ gives $r_j y_j=r_i y_j$,
so the signs agree. Cancelling a nonzero first or second component of
$y_j$ in $T(b)y=a_i y$ gives a choice $p(i)=j$ and $c_i$ satisfying

$$
a_i=e_{c_i}(b_{p(i)})
$$

simultaneously for every intertwined pair $a,b$.

`coordinate_eq` separates the characters $a\mapsto e_c(a_i)$. Setting one
entry to $2$ and the others to $1$ detects the index. The constant tuple
$2$ distinguishes the two orientations. Thus if $p(i)=p(k)$, the equality
$e_{c_i}(a_i)=e_{c_k}(a_k)$ for all $a$ forces $i=k$. Finiteness makes $p$
a permutation $\sigma$. Sign preservation gives $w=(\sigma,c)$ in
`EllipticSum.Stabilizer r`.

Now `classify` applies normalization to $w^*a$. The displayed formula and
$e_c^2=\mathrm{id}$ force $b_{\sigma(i)}=a_{\sigma(i)}$ for every $i$,
so $b=a$. This proves `Induces g w`. For any other induced order $v$ the
pair $v^*a,a$ satisfies the same formula, giving $v^*a=w^*a$ for all $a$.
Applying `coordinate_eq` to each entry proves uniqueness.

## Constructing representatives

Only this direction assumes `RealEllipticCorootStatement`. First `perm_lift`
constructs $f$ with $fT(a\circ\sigma)=T(a)f$ by induction on the number
of moved indices. The identity lifts to the identity. Otherwise choose a
moved $i$ and let $s$ exchange $i$ and $\sigma(i)$. They have the same
sign, so $s\sigma$ still preserves signs and has smaller support by
`Equiv.Perm.card_support_swap_mul`. Apply its lift first, using
$a\circ\sigma=(a\circ s)\circ(s\sigma)$. The representative from
`swap_lift` then changes $a\circ s$ to $a$.

Finally `realize` uses `invert_lift` on the subset where $c_i$ is true.
Applying this representative first changes $w^*a$ to $a\circ\sigma$,
after which the permutation lift gives $a$. Both compositions stay in
`neutral r` by `neutral_mul`. The argument also covers the empty set of
ordinary pairs.
