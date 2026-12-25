# Proof of cancellation for nonrelevant descent

`nonrelevantDescent` proves `NonrelevantDescentStatement` following
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.4(ii), pp. 1194–1195 with the auxiliary choices of vol. 1, II.1.14,
pp. 251–256. The transfer and elliptic reduction inputs are described in
`NonrelevantDescent`. The proof is finite-sum algebra together with one
interchange of a finite sum and an integral.

## The auxiliary dual identity

At an elliptic point $t$, multiplication of the index set $J$ by $j$
permutes the character sum. Choose $j$ with $\chi_t(j)\ne1$ (`separates`).
The sum equals its multiple by $\chi_t(j)$, hence is zero
(`sum_character`). For fixed $z$, the `multiplier` identity gives the
value of `act j z f` at $t$ as $\chi_t(j)\chi_t(\operatorname{tag}(z))$
times the value of $f$, and the second factor is independent of the
summation variable. Off the elliptic set every transformed test vanishes
by `support`. Thus `sum_action` gives zero as an identity of cuspidal
tests. Evaluation by $\sigma$ gives `sum_dual`, the first conclusion.

## The translated sum

For each $j$, translation of $Z$ by $\operatorname{lift}(j)$ preserves
the sum of the given values $a$. Sum these equalities over $J$ and
interchange the sums. The hypothesis on $a$ and linearity of $F$ turn each
inner sum over $J$ into $F$ applied to the zero dual trace of `sum_dual`.
Hence $|J|\sum_z a(z)=0$, and cancelling $|J|$ in $\mathbb C$ gives
`sum_translated`.

## The integrated weighted terms

For an `EllipticBlock` satisfying `Compatible`, `Transport` supplies at
each active $s$ an auxiliary action, a trace and, at each height $y$, a
functional to which `sum_translated` applies; this is `sum_value`.
Integrability on the active support and invariance of this support under
$Z$ justify passing the finite sum over $Z$ through the integral in
`sum_integral`.

By complementarity `descentE` is $d/[M\cap L_s:D_s]$, so `weight_eq`
writes the weighted term at an active $s$ as
`scalar` $\cdot\, d\cdot X(s)$ times the integral of `value`. Since `term`
vanishes off the active support, the sum over the upper support reduces to
the active support. The active sum is unchanged by each translation in
$Z$, using the inverse translation for the bijection (`translate_sum`).
After summing over $Z$ and interchanging summations, invariance of $X$
leaves `scalar` $\cdot\, d\cdot X(s)$ times the vanishing sum of integrals.
Cancel $|Z|$ to obtain `weighted_zero`. Together with `sum_value` this is
the second conclusion.

## Vanishing after elliptic reduction

Finally substitute the elliptic descent expansion of each upper stable
value into `induced`, interchange the two finite sums and apply
`weighted_zero` to every block in the expansion.
