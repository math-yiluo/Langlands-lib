# Elliptic regular orbital Fourier bounds away from central nilpotent translates

Let \(F\) be a characteristic-zero nonarchimedean local field and \(A\)
a finite-dimensional semisimple \(F\)-algebra with its module topology.
Use Borel structures on \(A\), the unit group, its central quotient and the
centralizer quotient of the regular elliptic element \(x\). The orbital
distribution uses Haar measures on the group and on the centralizer
(right-invariant on the centralizer), with a compatible quotient measure
and absolutely convergent integrals. The Fourier data are a continuous
nontrivial unitary additive character of \(F\), an invariant symmetric
nondegenerate \(F\)-bilinear form on \(A\), and additive Haar on \(A\).

`RegularOrbitalBoundsBelow` assumes the pointwise compact weighted
density bound for regular orbital Fourier transforms in semisimple
algebras of strictly smaller dimension over \(F\), for all the same
Fourier and orbital measure data there. Under that premise,
`EllipticFourierBoundOffCenterStatement` gives a local essential bound
on the norm times \(|\eta_A|^{1/2}\) of any locally integrable Fourier
density of the orbit of \(x\), near each point outside all central translates
of nilpotents. The essential bound uses the ambient additive measure
restricted to the open neighborhood.

On a compact open neighborhood of the target point,
`ellipticOrbitalAveragingComparison` replaces the orbital Fourier
distribution by a positive multiple expressed as a central quotient
conjugation average of a Schwartz–Bruhat test. The average has a locally
integrable density. It is invariant by change of variables, using
right invariance on the central quotient.

Choose a transverse clopen slice through a smaller semisimple centralizer.
Volume pushforward and Haar tensor factorization descend the average to
an invariant slice distribution. The Fourier transform of its extension
to the centralizer is supported in the closure of a compact saturation.
Apply the fixed-algebra implication of Corollary 6.2 in the centralizer
to that Fourier transform. Fourier inversion gives a weighted density
of the slice distribution, since the discriminant weight is even.
The slice discriminant and volume comparison then give an ambient
essential bound for the average density. Local uniqueness of densities
identifies that density on the original test region with the specified
orbital Fourier density times the comparison scalar.

The proof implements Harish-Chandra, *Admissible invariant distributions
on reductive p-adic groups*, AMS, 1999, Lemma 6.6 and §6.2 through
Corollary 6.13, printed pp. 39–41.
