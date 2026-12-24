# Smooth extension of the prime coefficients

`PrimeExtensionStatement` gives spectral regularity for the prime
operation in the real comparison of correction families. It concerns
Arthur's formula (17.7) in *An introduction to the trace formula* (2005),
§17, pp. 97–98. The application to the comparison coefficients is in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5(2). The smoothness assertion here follows by induction
from the triangular identity (17.9), using smooth division by the simple
linear factors of the ordinary theta function.

Let \(d\) be a smooth family for a root set and Levi space \(a\). For
every face \(Q\), `primeRegular R a Q` is dense in the real spectral
space. This is the domain where the ordinary and hatted denominators in
the defining sum for \(d'_Q\) are nonzero. The function on this domain
has a smooth extension to the entire space. Its limit at zero along the
domain exists and equals the value of the extension there. This justifies
`comparisonPrime`, which takes the filter limit along that domain.

The statement is for a fixed family. It concerns the spectral parameter
and does not assert the convergence of orbital integrals under changes of
the group element.
