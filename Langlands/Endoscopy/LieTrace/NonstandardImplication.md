# The nonstandard local implication

`NonstandardImplicationStatement` concerns a [Levi triple](../Nonstandard/Triple.md) over a characteristic-zero nonarchimedean local field, with a fixed algebraic closure. It allows arbitrary kernels \(P,Q\) for the same additive character, subject to two hypotheses.

* [`NonstandardCompatible`](../LieKernel/Analysis.md) requires the kernel analysis on each group. For every corresponding pair in the indicated regular classes, the identification of the Lie centralizers preserves the forms and transports the additive measures compatible with the exponential maps.
* [`NonstandardComparison`](../LieKernel/Comparison.md) requires finite rational transversals on both sides whenever both stable classes have a rational point. At every corresponding second pair \(z,w\), the sums of the first-variable kernel values over any such transversals agree after multiplication by the respective Weil indices.

The conclusion includes absolute convergence on each regular orbit for the fixed quotient measures. It requires that every test on either Lie algebra have a test on the other with [equal sums of normalized orbital integrals](Transfer.md) on **all** the specified classes, simultaneously for all choices of transversals. The same pair of kernels is used in both directions.

This is a derived formulation of the image problem in Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII.7, remark (8), pp. 91–92, adapted to the correspondence of *Endoscopie tordue* (2006 manuscript), §§1.7, 3.10, 4.10. The latter transfer assertion is not a premise. Passing to sums without the discriminant factors and varying the measures of individual representatives requires a separate normalization argument.
