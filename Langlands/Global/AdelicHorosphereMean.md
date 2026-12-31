# Expanding maximal unipotent orbits

`AdelicHorosphereMeanStatement` states a Cesàro equidistribution property for
a simply connected semisimple group \(G\) over a number field \(F\). The
cocharacter \(\chi\) must define a geometric Borel as its dynamic parabolic.
Write \(U\) for its dynamic unipotent group, \(i\) for the inclusion,
\(\Gamma\) for the diagonal image of \(G(F)\), and \(a\) for
`EisensteinGenericInjectivity.ray F χ 1`. Thus \(a\) is trivial at the
finite places and given by \(\chi(e)\) at infinity. The translate on the
right is \(a^{-n}\). Indeed \(i(x)a^{-n}=a^{-n}(a^ni(x)a^{-n})\),
and the conjugation on the right expands the infinite components of \(U\)
by the positive weights of \(\chi\).

Let \(D\) be a fundamental domain for \(\Gamma\) of positive finite Haar
volume \(m(D)\). Choose a relatively compact fundamental domain \(S\) for
the rational subgroup of \(U(\mathbb A_F)\), with Haar measure \(du\)
normalized by \(du(S)=1\). For any compactly supported Borel probability
\(\nu\) on \(G(\mathbb A_F)\) and compact \(K\) of \(m\)-null boundary,
`horosphereCount` is the real integral

\[
 c_n=\int\int_S\sum_{\gamma\in\Gamma}
  {\bf 1}_K(v^{-1}\gamma i(x)a^{-n})\,du(x)\,d\nu(v).
\]

The assertion is that \(N^{-1}\sum_{0\le n<N}c_n\) tends to
\(m(K)/m(D)\). There is no absolute normalization on \(m\). A point
mass at the identity gives the ordinary periodized test. Taking \(\nu\)
supported on the opposite unipotent group allows a second integration
in big cell coordinates.

## Origin of the statement

This is an internal formulation motivated by the mean ergodic theorem.
On the left quotient by \(\Gamma\), the periodization of the indicator of
\(vK\) has integral \(m(vK)=m(K)\) by unfolding, which accounts for the
right hand side after normalizing the quotient to mass one. For the
ergodic argument one would thicken the unipotent orbit in the opposite
parabolic directions, where right translation by \(a^{-n}\) keeps small
perturbations uniformly small. Null boundary allows approximation of the
test by continuous functions. This module states the limit and does not
prove the required ergodicity or approximation arguments.
