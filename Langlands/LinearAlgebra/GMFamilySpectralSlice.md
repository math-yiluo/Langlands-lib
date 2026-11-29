# Change of variables at fixed central parameter

In Lapid's integral (18), the two imaginary spectral parameters have a
common central coordinate. The substitution in the second parameter uses
their difference after transport to the same Levi space. This module
implements the substitution in Euclidean coordinates.

`spectralPairEquiv` keeps \(x\) and recovers the original second coordinate
from the difference functional. It sends \((x,\Lambda)\) to
\((x,B(x-\Psi^{-1}\operatorname{Riesz}^{-1}(\Lambda)))\). Its inverse sends
\((x,x')\) to \((x,\operatorname{Riesz}(\Psi(x-B^{-1}x')))\).

`exists_fixedCentralSlice` restricts this construction to a fixed first
parameter and a fixed central coordinate. Pairing the difference with the
central basis gives zero, so the difference lies in the relative space.
The linear part of the resulting affine map is injective. The equal
dimensions follow from the decomposition into the central space and its
orthogonal complement, so the affine map is a measurable embedding onto the
relative space.

Here `B` is the linear change from the transported coordinates to the
supplied coordinates of the second parameter. The measure \(\nu\) on the
second relative coordinates is supplied with the second adapted coordinate
map \(A\): the hypothesis says that \(A\) carries \(\nu\times dz\) to
Lebesgue measure on the spectral coordinates of the second parameter.
Hence \(\nu=c\cdot du\) for a positive constant \(c\), and
\(N=B^{-1}\circ A\) carries \(\nu\times dz\) to
\(|\det B|\cdot dx\). The affine slice map is \(u\mapsto y_0-Lu\) with
\(Lu=\Psi N(u,0)\). It pushes \(\nu\) to the relative Euclidean volume
with density \(c/\operatorname{gram}(Le_i)\), not to relative Euclidean
volume itself. The identity `gramVolume_mul_eq_of_map` gives
\(c\cdot\operatorname{gram}(\Psi e_k)\cdot\operatorname{gram}(z)
=|\det B|\cdot\operatorname{gram}(Le_i)\). After multiplication by the full
spectral Gram volume \(\operatorname{gram}(\Psi e_k)\) and the central Gram
volume \(\operatorname{gram}(z)\), the integral of \(g\circ f\) against
\(\nu\) is therefore \(|\det B|\) times the integral of \(g\) over the
relative space. The same pushforward shows that \(g\circ f\) is
\(\nu\)-integrable whenever \(g\) is integrable.

E. Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series* (2011), §8, p. 328, formula (18).
