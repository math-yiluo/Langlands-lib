# Matching of principal constant terms

Xu, *On Mœglin's parametrization of Arthur packets for p-adic quasisplit
Sp(N) and SO(N)*, Appendix A, pp. 946–950, uses compatibility of transfer
with parabolic induction in proving (A.1). `PrincipalDescentStatement`
isolates a sufficient condition for the geometric step of that argument
in the coordinates of [principal data](LocalPrincipalData.md). It applies
the [orbital integral formula](../SimultaneousTransfer/ParabolicOrbit.md)
to each rational orbit and compares the coefficients of the resulting
finite sums.

## Extension of an orbit

For a Levi orbit $x$ and an ambient orbit $y$, `Descent.Extends` requires
that $y$ have point $j(x)$ and that the Levi inclusion give a topological
isomorphism of the two twisted centralizers preserving their Haar measures.
It requires a commutator Jacobian $a$ as in `ParabolicChart.Jacobian` and
the relation

$$
 d_y = d_x\,\mathrm{root}(x)\,a
$$

between the discriminant multipliers in `Orbit.value`. The constant term
and the Iwasawa measure formula belong to `Descent`. These requirements
apply on both sides, with trivial twist on the ordinary group. In a
geometric realization one must select Levi rows on the locus where the
ambient centralizers and Jacobians have these properties.

## Coefficients

`Row.weights` records a pair of finitely supported complex functions on
the two sets of ambient orbits. The source sum has the transfer factors
as coefficients and the target sum has unit coefficients.
`Row.liftWeights` uses maps from the two finite sets of a Levi row into the
ambient orbits, adding coefficients whenever images coincide.
`Row.Lifts` requires maps extending the orbits as above, with the resulting
pair in the complex span of the ambient pairs. Thus a single linear
combination must reproduce both sides of the equation. This is a
condition on measured orbits and factors, independent of the tests.

`PrincipalData.RowDescent` imposes `Lifts` at every selected Levi row
for every stable cut and relevant Weyl label. The statement deduces
`MatchesConstants` from `RowDescent`. It leaves verification of the
orbit and transfer factor conditions for the chosen data as hypotheses.
