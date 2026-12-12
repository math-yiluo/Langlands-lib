# Weyl orbit expansion of a regular Cartan eigendistribution

`HasDistributionCentralCharacter` prescribes the scalars of central
enveloping elements acting on tests in the distribution pairing.
`exists_sum_exp_of_cartanRadialDistribution` applies this condition with
the highest-weight Verma character at \(\nu-\rho\). The hypotheses specify
a smooth additive Cartan slice \(x\mapsto b\chi(x)\), the slice tangent
identification, the adjoint eigenvalues on the slice, and a continuous
Haar representative on the regular locus. The complex Weyl orbit of
\(\nu\) is indexed without repetitions.

The proof first derives pointwise conjugation invariance wherever both
arguments are regular. Changing variables in the integrals against
compact smooth tests uses invariance of Haar measure under conjugation
and invariance of the distribution. Test uniqueness gives equality
almost everywhere on the open overlap of the two regular loci, and
continuity gives equality at each point of the overlap.

Local smooth test representatives inherit that conjugation invariance and
the right central equations by `harishChandraRegularEigenfunction`.
`eval_cartanRadialSymbol` identifies the prescribed scalar with evaluation
of the radial symbol at the slice form of \(\nu\). The Weyl symbol
surjectivity in `CartanRadialWeyl` then gives the hypotheses of
`exists_sum_exp_of_cartanRadialEquations`. On the open preconnected
chamber, the denominator times the representative is a sum of
exponentials with rates \(x\mapsto (w^{-1}\nu)(e(1\otimes x))\). The
coefficients are constant on the chamber.

This is the group-slice application of the constant-coefficient
radial-equation method in Harish-Chandra, *Discrete series for semisimple
Lie groups I* (1965), §12. The local test representatives and the change
of Haar variables give the passage from distribution equations to
the chamber equations used here.
