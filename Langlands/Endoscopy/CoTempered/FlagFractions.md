# From spectral fractions to regular functions on a Levi

`FlagSeries.fraction` supplies a normalizing fraction on the character
torus for use in the two reflections of AGIKMS, Theorem 6.5.1, p. 114.
The series is induced from the given rational parabolic. Its character
at a Levi element is the exponential of the pairing of the parameter
with the determinant valuations, multiplied in the exponent by $-\log q$.

Let $m$ have positive total order $r$ on the moving determinants. Along
the descending exponent line, the pairing at $s$ differs from the
pairing at zero by $rs$. Thus dividing the evaluation at $m$ by its
value at the marked point gives $(q^r)^{-s}$. This removes the fixed
shift from both the moving and residual coordinates.

`LineFraction.ofPoint` evaluates both polynomials at that regular
function. The integral power in the epsilon monomial is evaluated at
the corresponding group power of $m$ with the same shift correction.
This construction also covers negative powers without dividing by a
polynomial on the torus. Nonvanishing at some parameter follows from
the right half-plane estimate for the spectral fraction.
`FlagSeries.scaleOfLine` retains any specified nonzero orbit mass.

The resulting functions are regular on the full unramified torus. Their
quotient is prescribed on the exponent line only. The chosen positive
order and an expression in the corresponding spectral variable are
inputs. Compatibility with other normalizations away from the line
requires a separate comparison.
