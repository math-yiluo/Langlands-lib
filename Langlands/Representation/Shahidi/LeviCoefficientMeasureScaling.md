# Rescaling the Levi local coefficient

The local coefficient is defined by the relation
\(\lambda'(Af)=C_\chi(s)^{-1}\lambda(f)\) in Shahidi (1984), §0, p. 72,
equations (0.1)–(0.3). If the intertwining, source Jacquet and target Jacquet measures are
scaled by positive real numbers \(a,b,b'\), the coefficient is multiplied by
\(b/(ab')\).

`HasActionStableIntegral.smul_measure` keeps both truncation thresholds and applies
scalar integration under a rescaled restricted measure. `SmoothWeakIntegral.HasIntegral.smul_measure`
applies the same measure identity to each smooth linear functional. Thus the
source value scales by \(b\) and the target value scales by \(ab'\), including
the change to the vector-valued intertwiner. `IsLeviLocalCoefficient.smul_measures`
proves that the scaled rational function is regular on the same half-plane.
The p-adic specialization applies these identities to every allowed choice of
inducing Whittaker forms. A common rescaling of the two Jacquet measures preserves
the coefficient.

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures
for GL(n)*, Amer. J. Math. 106 (1984), 67–111.
