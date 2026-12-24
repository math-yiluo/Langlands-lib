# Character integrals and regular orbital matching

For the elliptic torus of \(\mathrm{SL}_2\) in Kaletha's *Lectures on the
Stable Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75,
one can test the regular transfer equations by integrating against torus
characters. This criterion combines geometric transfer with the comparison
of the two presentations in the spirit of *Covers of reductive groups and
functoriality*, Proposition 4.5.1 and Remark 4.5.2. It uses only
one-dimensional characters on the endoscopic side.

`TransfersComparisonFamily` takes a group function \(f\), a genuine function
\(\phi\) on the cover and an auxiliary function \(A_\rho\) for each continuous
character \(\rho\) of \(E^\times\). These functions are supplied independently.
The predicate imposes the regular equations `TransfersRoot` for \(\phi\)
and `TransfersAuxiliary` for every \(A_\rho\), every continuous \(\chi\)-datum
with its inverse restriction as torus parameter, and every auxiliary scale
\(s\in F^\times\). The absolute value, normalization \(L\), pinning \(t\)
and system of orbital measures are common throughout.

Suppose \(g\) is a continuous ordinary transfer of \(f\), the local class
description holds, \(L^2=\kappa(-1)\), the torus characters separate points
and the torus measure \(dt\) is Haar. For continuous \(\phi\) and \(A_\rho\),
`transfersRoot_iff_characterMatch` and `transfersAuxiliary_iff_characterMatch`
identify each regular equation with equality of the corresponding character
integrals and
\[
    I_g(\theta)=\int_T g(z)\theta(z)\,dt(z)
\]
for every continuous character \(\theta\) of \(T\). The auxiliary criterion
also allows any individual \(\chi\)-datum and torus parameter satisfying
the comparison equation.

Indeed, undo the genuine or twisted Hilbert lift to obtain a continuous
torus function \(k\). The comparison of orbital equations says exactly that
\(k\) transfers \(f\). The regular locus is dense, so this amounts to
\(k=g\). The Fourier uniqueness criteria of `CharacterMatching` express
that equality in character integrals.

`transfersComparisonFamily_iff` combines the criteria into
`HasCharacterIntegrals` with prescribed values \(I_g\), assuming existence
of one continuous \(\chi\)-datum. In the forward direction it suffices
to use that datum and \(s=1\) for each \(\rho\). In the reverse direction
the criterion applies to every allowed datum and scale.
`realTransfersComparisonFamily_iff` and `padicTransfersComparisonFamily_iff`
use the normalized transfers of a smooth compactly supported real test
and a p-adic Schwartz–Bruhat test, respectively, for a non-norm and
compatible orbital measures. The local character constructions give both
separation and the required \(\chi\)-datum. Neither criterion requires a
support restriction on the family of character integrals.
