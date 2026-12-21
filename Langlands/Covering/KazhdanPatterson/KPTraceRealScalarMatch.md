# From scalar translates to central averages at a real place

`RealScalarMatch` packages a sufficient local condition for the real
double cover. At a fixed rational root $x$ and fixed sign $b$, it asks for
`kpTracePlaceMatch` with the same corrected star coordinate for every pair
of translates
$$
g\mapsto f(aI\,g),\qquad y\mapsto u(s(a)y),
$$
where $a$ runs through the units of the completion and $s(a)$ is the
Bruhat lift of $a^2 I$. The condition uses the original Weyl weights and
centralizer quotient measure.

`exists_realAveragedMatch` takes prescribed central Haar measures and
characters satisfying `ArchPowerCharacters`. It provides a single real
$d>0$ such that, if $x^2$ is regular semisimple and the above condition
holds for continuous compactly supported $f,u$ with $u$ positive spin
radial, the central averages of $f$ and $d u$ satisfy `kpTracePlaceMatch`.

This reduction combines two changes of variables. Transport the linear
centre measure and character to the units of the completion. Use
`exists_realCentreAverage` on the cover with this scalar measure. The star
coordinate projects to the square of the local image of $x$, and a square
has square determinant. Thus the comparison on positive elements applies.
Exchange scalar and orbital integration using the compact scalar support
lemma on the linear side and `coverOrbitalIntegral_swap_scalar` on the
cover. The two outer integrals agree by the pointwise translate hypothesis.
