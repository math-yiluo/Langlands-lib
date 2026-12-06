# Reduction of the normalized adjoint identity

`adjointReduction` proves `AdjointReductionStatement`. It uses `UnnormalizedAdjointStatement` and `UnitaryPairFactorConjugationStatement` to prove `AdjointStatement` for the operators evaluated from the given rational presentations.

Fix the two presentations \(P,P'\) and write \(\theta(t)=-\sigma\bar t\). On the compact picture let \(X(t)\) be the integral pairing of the restriction of \(g\) with the chart numerator of \(P\) at \(t\) applied to the restriction of \(f\). Let \(Y(t)\) be the integral pairing of the chart numerator of \(P'\) at \(\theta(t)\) applied to the restriction of \(g\) with the restriction of \(f\), using the tensor reindexings of `AdjointStatement`. The proof studies

\[
  D(t)=\overline{P'.\operatorname{denAt}(\theta(t))} X(t)
             - P.\operatorname{denAt}(t)Y(t).
\]

## Entire continuation on the compact picture

`extendParameter` realizes the fixed compact restrictions by sections at \(t\) and \(\theta(t)\). The pairing with each resulting chart value is integrable by smoothness and compactness. The chart numerator has finitely many terms with regular scalar coefficients. Extending the integral functional from its integrable submodule makes the integrated chart value a finite linear combination of those coefficients. For \(Y\) the conjugate of the integral is the linear functional, since the chart enters the first argument of the Hermitian form. Conjugation of the coefficients together with conjugation of the parameter preserves entireness, so both \(X\) and \(Y\) are entire and the same holds for \(D\).

## The identity on a common convergence cone

For each block choose its real central sign \(c_i\), the action of \(-1\). Put \(a=\prod_{(i,j)\in\operatorname{inv}(\sigma)}c_i^{N_j}c_j^{N_i}\). The inverse-inversion correspondence sends \((i,j)\) to \((\sigma j,\sigma i)\), with conjugate spectral differences at \(\theta(t)\). The pair-factor input and the product identities of `NormalizingFactorConjugation` give \(n'=\bar n\) and \(d'=a\bar d\) for the normalizing numerators and denominators at these paired parameters.

On the common deep cone the unnormalized presentations give the convergent intertwining integrals. Their pairings \(X_0,Y_0\) satisfy \(X_0=aY_0\) by the unnormalized adjoint input and `inducedEval_weylProduct_mul`. The presentation identities, after canceling the nonzero unnormalized denominators, give

\[
  n X(t)=P.\operatorname{denAt}(t)\,d X_0,\qquad
  \bar n' Y(t)=\overline{P'.\operatorname{denAt}(\theta(t))\,d'}\,Y_0.
\]

Since \(a\) is real, these equations imply \(nD(t)=0\). The L-polynomials are nonzero at zero, which guarantees \(n\ne 0\) on a sufficiently deep cone. Thus \(D\) vanishes there. The analytic identity theorem makes \(D\) vanish on the entire parameter space. At the requested parameter the two presentation denominators are nonzero by regularity, so dividing recovers the two pairings of `AdjointStatement`.

The target is the compact Hermitian adjoint corresponding to the use of property (4) in C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §I.1, pp. 607–608, and §II.3, p. 647. The proof uses the algebra of the rational presentations from `Normalized` and the compact charts of `Basic`.
