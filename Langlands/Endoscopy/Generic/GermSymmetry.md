# Symmetries of local character germs

`Langlands.Endoscopy.Generic.GermSymmetryStatement` gives a criterion for
`OuterCompatible` in the regular comparison of Appendix D.3 of AGIKMS
(arXiv:2410.13504v3, pp. 182–187). It is an internal step in using the
invariant tests of Remark 1.6.2 (pp. 22–23). In particular, one can check
the criterion before choosing any of the contracting charts.

Fix a `GermModel` $A$ over a nonarchimedean local field of characteristic
zero, and a continuous group automorphism $c$. Write $e$ for its chart
from the Lie algebra space to the group, with $e(0)=1$. The hypothesis
`A.Symmetry c` asks for a continuous linear automorphism $E$ of the space
satisfying all three conditions below.

* Near the identity, $E^{-1} e^{-1}(x)=e^{-1}(c^{-1}x)$.
* $E$ preserves the nondegenerate bilinear form used for Fourier transform.
* Each regular orbital distribution is invariant under pullback by $E^{-1}$.

There is then one complex linear map on Lie algebra tests which works
for every sequence of square dilations and every family of group tests
satisfying `A.Scaled`. Transporting the transformed test through the chart
agrees eventually with pullback by $c^{-1}$, the map commutes with Fourier
transform, and all regular orbital distributions are fixed. This argument
needs neither an action on the lower orbits nor an invariant chart domain.
The hypothesis on each regular orbit is substantive. Preservation of the
union of the regular orbits alone would not suffice.
