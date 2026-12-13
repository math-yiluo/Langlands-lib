# Stabilization of the truncated simple-root integral

For adjacent indices $i,j$, write $s$ for their transposition, $X=z(e_i-e_j)$,
and $L_g(l)$ for the integral of `rootValueAt` over the ball of order at least
$-l$. The spherical vector in the integrand has parameter $z$ times the lattice
modulus. Define `truncatedRoot` by $D_g(l)=L_g(l+n)-X L_g(l)$. This finite
difference is designed to cancel a geometric tail of ratio $X$.

`eventually_truncatedRoot` assumes that $D_1(l)$ is eventually constant with
value $A$, that $z$ has the required scalar value, and that the uniformizer has
order one. It proves that $D_g(l)$ is eventually $A$ times the spherical vector
at $g$ with parameter $(z\circ s)$ times the lattice modulus. The threshold may
depend on $g$.

This is a finite truncation argument derived from `KPSphericalRootValue` and
`KPSphericalBallIntegral`. Translation of the root variable preserves both
balls once they are sufficiently large. Dilation by a torus element shifts the
truncation index and contributes the Haar factor that changes the lattice
modulus at the swapped exponent back to the original modulus. Integral
diagonals preserve the balls. After Iwasawa decomposition, the torus dichotomy
in `KPSphericalModel` either forces both values to vanish by a nontrivial
central character or reduces the calculation to the assumed value at the
identity with a fixed shift of the index.
