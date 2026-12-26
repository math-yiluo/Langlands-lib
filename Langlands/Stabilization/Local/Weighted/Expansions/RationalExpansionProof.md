# Descending the expansion from numerator coordinates

`rationalExpansion` proves `RationalExpansionStatement`. This is the
expansion in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.3.3(ii), p. 283 and II.3.4, pp. 284–285, with the roots
written as numerators over a common positive denominator $N$. The proof
deduces it from `orbitalExpansion`, the expansion of II.3.2(ii),
pp. 280–282, for integral roots. It clears the denominators by the change of
variables $t\mapsto t^N$ and then removes the inactive roots.

Normalization: the absolute value is residue normalized and Haar measures
are fixed throughout. The sign $(-1)^{n_L}$, $n_L=\dim a-\dim L$, of the
inversion II.3.2(3), p. 281, stays explicit. The weights $b_L$ are the
signed volumes $m(\alpha,\gamma)\operatorname{sgn}(\alpha,\gamma)$ of
II.3.2(5), p. 282, and II.3.4(1), p. 284, computed from the vectors
$q_i(\alpha)\alpha$ and multiplied by $2^{-n_L}$ because the sum runs over
both signs of each root.

The private lemmas of the namespace `RationalRows` are `left_inverse`,
`replace_right`, `induced_eq`, `active_sum` and `transport`.

## Pullback of the estimates

Put $P(t)=t^N$. By `powerChart`, the character with numerator $m$ and
denominator $N$, evaluated at $P(t)$, agrees near one with the integral
character $m$ evaluated at $t$. Intersect the neighbourhoods for the finitely
many restricted roots, including zero. The induced family `inducedFamily`
evaluates the correction family at a chosen parabolic, and this parabolic is
a subset of the ambient root set. So near one all factors of its product
agree: the family induced from the rational correction family at $P(t)$
equals the family induced from the integral correction family
`correctionFamily` at $t$ (`induced_eq`), and so do their values at zero. Pull back each shifted function $f_K$ by $P$. By `powerChart`,
power-saving equivalence for the radius $d$ is equivalent to power-saving
equivalence after pullback, for the radius $d\circ P$. The relation is
unchanged on replacing the right side by a function that agrees with it near
one (`replace_right`). This gives the corrected estimates of
`OrbitalExpansionStatement` for the pulled back families, and
`orbitalExpansion` applies with radius $d\circ P$.

## Returning to the original variables

`orbitalExpansion` gives a representative $g$ in numerator coordinates. The
proof pulls $g$ back along a local left inverse $Q$ of $P$ (`left_inverse`).
Coordinate $i$ of $Q$ is the rational character whose numerator is the
$i$-th coordinate vector and whose denominator is $N$, replaced by the unit
one where that value is zero. The character identity of `powerChart` shows
that $Q(P(t))=t$ on a neighbourhood of one. Hence $(g\circ Q)\circ P$ agrees
with $g$ there. This suffices for the power-saving estimate, by the reverse
direction of `powerChart`. It also suffices for the germ along `atOne`,
whose filter is finer than the neighbourhood filter of one.

## Identifying the coefficient sum

By `rationalSpaceLaws`, pullback by $P$ is a linear equivalence of germs. It
sends each rational class sum `rationalClassSum` to the integral `classSum`
with the same weights. So it suffices to compare the two contracted tensors
after pullback, and by linearity on each element $B_i$ of the orbital basis
(`transport`). There, contraction with $w_L$ contributes the same scalar
$w_L([B_i]_L)$ and the same inversion factor $(-1)^{n_L}$ on both sides.
Regrouping by `sum_classSum` turns the sum over lattice classes into the
full sum `basisSum` over root bases.

A basis containing an inactive root $\chi(\alpha)$ has the zero vector
$q_i(\alpha)\alpha$ at that root. Its weight vanishes by `basisWeight_laws`,
since the sign factor of that root is zero. This matches the convention of
II.3.2, p. 281, that $m(\alpha,\gamma)$ and $\operatorname{sgn}(\alpha,\gamma)$
vanish when one of the vectors is zero. Hence the full basis sum is
unchanged on intersecting the numerators with `active` (`active_sum`), even
when no basis of rank $n_L$ survives. This corresponds to II.3.4,
Remarque (3), p. 285: the classes of bases not formed from the roots
attached to $B_{\mathcal O}$ contribute zero. Summing over the Levi spaces
$L$ gives the formula of `RationalExpansionStatement`.
