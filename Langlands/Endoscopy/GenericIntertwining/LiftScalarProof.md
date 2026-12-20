# Comparing the determinant and the two inversion products

`liftScalar` proves `LiftScalarStatement`. With the notation of
[`LiftScalar`](LiftScalar.md), the multipliers $\kappa=\lambda^{-1}\epsilon$
of two consecutive changes of positive systems satisfy
\[
  \kappa_1\kappa_2=\kappa_{21}\chi(x).
\]
This is the scalar calculation in AGIKMS, arXiv:2410.13504v3,
Appendix A.6, pp. 151–156, using Lemma A.6.2 in the proof of Lemma A.6.1
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The theorem assumes `Compatible F C`. Applying it to intertwining operators
also requires realizing those data and identifying $\chi(x)$ with the
central character on the discrepancy of the lifts.

For both rank-one records `RankOne.square` proves $f(a)^2=d(P(a))$.
The split case is the supplied square law. In the unitary case
$(c^2b^{-1})^2=c^4(b^2)^{-1}=b^2$, since $c^4=b^4=1$. The two copies
of the quadratic class have determinant product one.

`sum_weight` applies the injective embedding to the sum of the weights
and groups the absolute coroots by the fibres of the restriction map.
The formula on p. 154 describes restrictions by positive multiples.
Here `Compatible.weights` uses equality of labels, so a weight and its
double have separate fibres. Each coroot occurs once by `Compatible.maps`,
and `Compatible.lift` identifies the total in the ambient lattice with the
image of $x$.

In `epsilon_pairs`, duality and the determinant splitting replace
each pair $e(\beta)e(-\beta)$ by $\chi(t_\beta)d(H_\beta)$. Taking
products gives $\chi(x)d(\sum H_\beta)$. In `lambda_pairs`, the
class decomposition, the rank-one square calculation and the equality
of opposite factors give $\prod f(a)f(-a)=d(\sum H_\beta)$.

`Path.inversion` expresses each quotient as a product over the indices
with sign pattern $+,-,+$. Both paths use indices in the first system,
including for the second step. Applying the formula to $e$ and to $f$
and substituting the two pair calculations gives
\[
  \epsilon_1\epsilon_2\epsilon_{21}^{-1}
    = \chi(x)\lambda_1\lambda_2\lambda_{21}^{-1}.
\]
The private lemma `quotient` rearranges this equality in the group of
complex units to give the multiplier identity.

`liftScalar` applies `Compatible.compare` with `rootInversionProduct`
for the two additive groups of indices.
