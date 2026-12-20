# Parabolic terms of the principal transfer

The terms in Xu, *On Mœglin's parametrization of Arthur packets for p-adic
quasisplit Sp(N) and SO(N)*, Appendix A, pp. 946–947, (A.2), use normalized
Jacquet modules and parabolic induction. The definitions here express these
terms in the packet table's coordinates. They make no compatibility assertion.

## Representations and traces

For a local group $L$, `PrincipalCuts.connected L` uses the open subgroup
specified by `identity`, with the pullback of the Haar measure along the
inclusion. `restrict` restricts tests and `restriction` restricts the entire
chosen model of an irreducible representation of $L$. This retains all
constituents and multiplicities when $L$ is disconnected. There is no
index factor in either restriction.

`Ordinary` supplies $P=M U$ inside this open subgroup with the semidirect
product data, closedness and admissibility needed by the functors and traces.
`Ordinary.jac` takes the character of `jacquetFunctor` on the restricted
model with the specified measure on $M$. `Ordinary.term` takes the character
after applying `normalizedInductionFunctor` to that same module, with the
measure of the open subgroup. These definitions do not need a decomposition
of either representation into irreducibles.

For a GL comparison $Y$ and a cut $s$, `GLComparison.CutLevi` identifies a
measured Levi with the product of diagonal blocks. The embedding and radical
are fixed by the block maps in the target coordinates of $Y$. Write $r$ for
reversal. `jacquetOperator` includes the normalized Jacquet module at $s$ in
the family of modules, projects to the component at $r(s)$ and applies the
coefficient of the unsigned operator from `TwistedAubert.GLChain`. At a
stable cut this gives the action on the Jacquet module itself. The diagonal
block vanishes at a nonfixed cut. `CutLevi.jac` uses this endomorphism for
the twisted character with the Levi Haar measure. Only fixed cuts are needed
for the comparison.

## Tests and transfer

`PrincipalCuts.Descent` uses a parabolic chart in automorphism coordinates
with the same embedding on the Levi and the twisted Levi. It specifies the
Iwasawa measure identity $dg=dm\,du\,dk$ under $(m,u,k)\mapsto i(m)uk$.
Its linear map on Schwartz–Bruhat tests has the pointwise formula

$$
 f_P(y)=\delta_P(y)^{1/2}\int_{U\times K} f(k^{-1}j(y)uk)\,du\,dk.
$$

Products involving $j(y)$ use the actions on the twisted space. This is
Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§5.4, p. 125, for the trivial character. The positive root is specified
by the modulus in [the parabolic chart](../SimultaneousTransfer/ParabolicIntegral.md).
`Ordinary.Constant` requires that the chart use the given $M$ and $U$.

`Orbit.value` multiplies the integral on the quotient by the full twisted
centralizer by a supplied positive discriminant weight. `Row.Matches`
equates a nonempty finite sum on the ordinary side with a finite sum on
the twisted side weighted by transfer factors. An empty twisted sum forces
vanishing. A row specifies the points, quotient measures, weights and
factors. Identifying these with regular matching classes, square roots of
absolute discriminants and normalized transfer factors, and identifying
which parabolics occur, are additional geometric requirements. Arbitrary
rows and semidirect product data alone do not determine endoscopy.
