# Integral directions of constant valuation

For Levi root coordinates $C$, let $S$ denote the distinct nonzero
restricted characters, and $R$ the ambient roots. The `integralDual` is
the additive subgroup of the Euclidean space consisting of vectors $u$
such that

$$
\langle C.\mathrm{vec}(\alpha),u\rangle\in\mathbb Z
\quad\text{for all }\alpha\in S.
$$

`pairing` is the corresponding integer-valued additive homomorphism
for each $\alpha$. There is no assumption that the characters span
the whole space.

## Simultaneous nonvanishing

Let $p$ be prime with $p>|R|$. By `exists_integral_vector` in
`RestrictedCoroot`, each pairing separately has a positive value at
most $|R|$ and hence is nonzero modulo $p$. The number of pairings
is $|S|\le |R|$. The lemma `exists_avoid_kernels` applies to these
homomorphisms into $\mathbb F_p$.

The lemma uses induction on a family of fewer than $p$ homomorphisms.
Suppose $y$ works on the old family, and $x$ works for the new member.
Try $y+kx$ using natural representatives of $k\in\mathbb F_p$. For
each homomorphism $f$ with $f(x)\ne 0$, avoid $-f(y)/f(x)$. A member
with $f(x)=0$ already works at $y$. Including the formal quotient by
zero in the excluded set still leaves fewer than $p$ forbidden values.
This gives `exists_regular_mod`, a single $u$ with all pairings
nonzero modulo $p$.

## Integer coordinates

For any $u$ in the integral dual, `exists_integer_coordinates` composes
the functional $v\mapsto\langle C.\mathrm{vector}(v),u\rangle$ with
a rational linear map $\mathbb R\to\mathbb Q$ taking $1$ to $1$.
Such a map exists by linear duality. It fixes the integer values on
$S$. When the coordinate index is finite, clear the denominators of
its values on the coordinate vectors by a common $d\in\mathbb Z\setminus
\{0\}$. The resulting integer vector $w$ satisfies

$$
\sum_i \alpha_i w_i=d\,\mathrm{pairing}(\alpha,u)
\quad(\alpha\in S).
$$

Taking the vector $u$ from `exists_regular_mod` gives `exists_direction`.
The nonzero values have the same $p$-adic order as $d$, which may be
positive. The construction includes $S=\varnothing$.

This is an internal arithmetic construction for `LeviSeparation`.
Its motivation is the separation of the constant part of logarithmic
germs in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.3.1, pp. 276–278 and II.4.6, pp. 306–307,
in the range of the size hypothesis of I.6.1, p. 157. This module
does not evaluate germs or assume any local field.
