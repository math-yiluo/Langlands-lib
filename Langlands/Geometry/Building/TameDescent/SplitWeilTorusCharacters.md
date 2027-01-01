# Character congruences on finite products and split tori

The following two reductions use functoriality of character congruences
and base change of the character lattice.

## Product coordinates

`SplitWeilDepth.mem_characterCongruence_product_iff` treats a commutative
group scheme $H$ over a field, with an isomorphism to a finite product of
commutative group schemes $Q_i$. At any nonnegative depth the character
congruence on $H$ holds exactly when it holds on each projected point.
Functoriality gives necessity. For sufficiency, let $p_i$ be the projection
and $q_i$ the coordinate insertion transported back to $H$. Then

$$
x=\prod_i q_i(p_i(x)).
$$

The proof checks this equality after every projection using
`piPointsEquiv`. Projection after insertion gives the identity on the
matching factor and the constant unit on every other factor.
Functoriality along $q_i$ and closure of the subgroup under products now
give the result.

## Extension of a split torus

Let $T$ be split over $L$, let $\Omega/L$ be a field extension and let $v$
be an additive valuation on $\Omega$ with values in $\mathbb R\cup\{+\infty\}$.
At $r>0$, `SplitWeilDepth.mem_extended_of_split_iff` characterizes the
congruence of the extended point of $x\in T(L)$ by the inequalities

$$
r\le v\bigl(\iota(\chi(x)-1)\bigr)
\qquad (\chi\in X^*_L(T)),
$$

where $\iota:L\to\Omega$ is the structure map. Splitness makes base change
on rational characters surjective. The proof rewrites evaluation by
`rationalCharacterEval_extend`, uses the positive-depth unit criterion,
and moves the subtraction inside $\iota$.
