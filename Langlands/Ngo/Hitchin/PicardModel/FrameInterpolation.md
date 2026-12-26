# Polynomial interpolation over a nilpotent thickening

`FrameWeil.interpolate` is an auxiliary lemma for the connectedness of
spaces of frames. Let \(B\) be a formally smooth algebra over a Noetherian
ring \(A\). Suppose two \(A\)-algebra maps \(f,g:B\to A\) agree modulo
the nilradical. They are the values at \(0,1\) of a map \(p:B\to A[X]\)
whose reduction is constant.

For \(b\in B\) put \(d(b)=f(b)+X(g(b)-f(b))\), viewing coefficients as
constant polynomials. This formula preserves addition, the unit and
scalars. The multiplicative defect vanishes at both endpoints and is
nilpotent since \(d(b)-f(b)\) is nilpotent for every \(b\). Thus \(d\)
defines an algebra map to the quotient of \(A[X]\) by the intersection
of the nilradical with both evaluation kernels. This ideal is nilpotent
by Noetherianity. Formal smoothness gives a lift to \(A[X]\), and the
three inclusions of the ideal give the endpoint and reduction assertions.
