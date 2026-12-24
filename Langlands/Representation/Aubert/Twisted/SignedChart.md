# Lifting a comparison with a component sign

Let $H$ be an open subgroup of index two with a distinguished outside
involution $d$. For $z\in\mathbb C$ satisfying $z^2=1$, `signCharacter`
is trivial if $z=1$ and is the quotient character if $z=-1$.
`signCharacter_outside` proves its value at $d$ is $z$.
Every cut orientation sign satisfies this square identity by
`orientationSign_mul_self`.

Suppose two full smooth representations $A,B$ have been identified on
restriction by an isomorphism $j$ in any connected group coordinates.
If $B(d)j=zjA(d)$, `signedChartLift` gives the isomorphism
$A\simeq B\otimes\mathrm{signCharacter}(z)$ on the original spaces.
On $H$ the proof uses surjectivity of the chart and triviality of the
character. At $d$ the two signs cancel. These tests imply equivariance
on the full group by the two-coset decomposition.

`signedChartLift_apply` retains the original map on vectors and
`signedChartLift_natural` preserves a commuting square of full maps when
both comparisons have the same sign. This is an internal deduction for
tracking the choice of extension in the setting of AGIKMS Appendix B.
