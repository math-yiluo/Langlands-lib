# The centre differential on a Levi slice

Let \(j:M(F_\infty)\to A\) be a group homomorphism, \(z\) a central
element of the complexified enveloping algebra of \(M(F_\infty)\), and
let \(f\) and \(df\) be complex-valued functions on \(A\).
`HasLeviCentreLeftAction` requires the fibre
\(m\mapsto f(j(m)x)\) to be smooth for every \(x\), and gives \(df(x)\)
by applying \(z\) to this function and evaluating at the identity.

`LeviCentreSliceDifferentialStatement` identifies \(df(j(m)x)\) with the
value at \(m\) of the right centre differential of the fixed slice at \(x\)
when \(M\) is connected reductive. The fibre at \(j(m)x\) is the right
translate by \(m\) of the fibre at \(x\). The centre action commutes with
that translation by `plotSmoothRightAction_center` and
`adelicEnvelopingCenterConjugation`.

The other two conclusions concern a left action on \(A\). When left
multiplication by \(a\) scales \(f\) by a constant and \(a\) commutes
with \(j(M(F_\infty))\), the fibre at \(ax\) is the same scalar multiple
of the fibre at \(x\). Linearity gives the same covariance for \(df\).
When \(f\) is invariant under left multiplication by a subgroup normalized
by \(j(M(F_\infty))\), moving an element of this subgroup past the fibre
variable conjugates it within the subgroup. Thus the two fibres are equal,
which gives invariance for \(df\).

On a standard Levi embedded in an ambient adelic group, these results
apply to the canonical split centre and the outer parabolic radical.
The slice identification is derived from the equivariance of the
enveloping differential under right translation. It is the differential
identification used when applying right-equivariance of the regularized
diagonal period to the Levi slice. [M. Zydor, *Periods of automorphic forms over reductive subgroups*, Theorem 4.1(4), p. 33](https://arxiv.org/pdf/1903.01697v2#page=33)
