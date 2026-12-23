# Semisimple lifts on the remaining embeddings

For the comparison of Mœglin–Waldspurger I.6.3(13), the same
[norm characters](DiagramEvaluation.md) give two sets of coordinates.
`onSupport` restricts to the symmetric rows with nontrivial dual norm.
The sign relation puts the values in the norm-one subgroup, and transport
of the embeddings gives equivariance. `onSupport_values` restricts the
semisimple value condition to these rows.

For the other rows the geometric construction still needs a lift, even
when the root contributes no character. Write $z$ for the root norm,
$a$ for the group denominator and $d$ for the scaled Lie denominator.
`auxLift` uses the [residual argument](ResidualLift.md) for the doubled
case on a multipliable row and for the ordinary case otherwise. Its
special values, computed by `auxLift_one` and `auxLift_neg_one`, are

| Row | $z=1$ | $z=-1$ |
|---|---|---|
| Multipliable | $2$ | $-d$ |
| Other | $d/a$ | $-2/a$ |

This is an auxiliary choice. In particular it leaves the list of root
characters unchanged. `auxLift_support` proves agreement with the
original lift on the support, using the dual cycle and coroot system to
show that the nontrivial symmetric dual norms equal $-1$.

On a symmetric row, `AllSigns` requires that the sign automorphism
negate both denominators. This holds for the adapted data from a signed
denominator. The reversal formula then gives $t/\tau(t)=z$ for the
lift $t$. On the two copies of an asymmetric row `outerValue` uses
$t$ and $t/z$, so the quotient is $z$ or $z^{-1}$ according to the copy.
Evaluating in each embedding preserves these identities and commutes
with the Galois action. `outerLift` thus supplies the required lift of
the degree-one point off the support.
