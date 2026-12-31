# Proof of the cancellation in VII.8.3

`descentCover` applies the computation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.8.2–8.3,
pp. 918–919, to the rational sum of VII.8.1(1), p. 917.

## Evaluating the average

The rational representatives form a finite set. `Filter.eventually_all`
therefore gives a common bound for `Matches` and `Comparison` at all
representatives. Intersect this condition with the assumed eventual
reordering to obtain an auxiliary set $W$ containing $V$ and the same
conclusions for every larger set.

Fix $d$ and abbreviate $U=Y.U(W,d)$, $b=Y.b(W,d)$ and
$s_a=Y.s(W,d,a)$. Write $A_a$ for the invariant coefficient of the
simply connected expansion at $a$ and $\iota_a$ for its pullback on
tests. For each $a\in U$, apply `DescentEliminationStatement` with
`DescentIdentityStatement` to the test $\iota_a(f_d)$. The forgetful
map, ordinary coefficient comparison, transfer compatibility and
stabilization equality all come from `Matches`. Its Weyl equivalence
identifies the Weyl order with the same number $n=|W^G(\mu)|$ for
every $a$. This gives $X[d,a]=n A_a(\iota_a(f_d))$.

By definition the dual pullback evaluated at $f_d$ is
$(\iota_a^*A_a)(f_d)=A_a(\iota_a(f_d))$. Expand the finite sum of linear
forms and use multiplicativity of the character to get
$$
\frac{1}{|U|}\sum_{a\in U}\omega(s_a b) X[d,a]
= n\,\omega(b)\left(\frac{1}{|U|}\sum_{a\in U}
    \omega(s_a)\,\iota_a^*A_a\right)(f_d).
$$
The linear form in parentheses is `Cover.average`. Both the cover level
and the test map may vary with $a$.

## Cancellation in the rational sum

Write $c_d$ for the height lattice covolume, $r_d$ for the rational
component index and $\tau'_d=\tau_d c_d^{-1}$. The hypothesis
`Comparison` specializes Proposition VII.4.3, p. 800, with the modified
Tamagawa number of the simply connected cover equal to one. It identifies
the average with $(\tau'_d)^{-1}$ times `Cover.unipotent d`.

Insert the reordering, distribute the prefactors and substitute the two
evaluations above. Since `Volume.mass` is $\tau_d r_d^{-1}c_d^{-1}$,
the scalar identity used by `cancel_cover_volume` reduces to
$$
n^{-1}(\tau_d r_d^{-1}c_d^{-1})\,n\,(\tau_d c_d^{-1})^{-1}
= r_d^{-1}.
$$
The finite Weyl group has positive order, $\tau_d\ne 0$ by hypothesis
and $c_d\ne 0$ by `ZLattice.covolume_ne_zero`. Thus the contribution
of $d$ is $r_d^{-1}\omega(b)$ times the unipotent evaluation on $f_d$.
The common inverse order of the aligned self-transporters factors out
of the sum, giving VII.8.3(1) under the stated hypotheses.
