# Vanishing of constant terms by compact smoothing

`centrallyFiniteFunctionConstantTerm` proves
`CentrallyFiniteFunctionConstantTermStatement` for every parabolic pair.
The spherical estimate remains a hypothesis. The proof combines the
constant-term argument of Harish-Chandra, *Harmonic analysis on real
reductive groups I* (1975), §16, Lemma 1, printed pp. 144–145 and §18,
Theorem 1, pp. 147–148, with smoothing on the zero group.

1. `exists_projectedCentralAnnihilator` realizes the function in the smooth
   module with a cofinite ideal of central equations after projecting the
   directions onto the Lie algebra of the zero group.
2. `integrable_nilradicalTranslate_of_rapidXiDecay` gives absolute convergence for the original
   function. `exists_integrable_line_weight` supplies an integrable spherical
   weight on $n\mapsto nm\exp Y$.
3. For any smooth kernel with compact restricted support,
   `integral_nilradical_zeroAverage` gives vanishing of the averaged integral
   by applying the differential-family theorem. This uses order-zero decay of
   the original function and transfers derivatives to the kernel.
4. `integral_eq_zero_of_zeroAverage` exchanges the integrals and uses continuity
   and compact bumps to obtain vanishing at the identity, hence for the
   original function.
