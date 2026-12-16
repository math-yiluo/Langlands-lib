# A first lower-root equation for adjacent discrete blocks

`Wall.realDoubleWallStandard` proves `Wall.RealDoubleWallStandard`. Take two
real induced blocks with complex character data $d,e$, equal positive absolute
weight $q$ and exponents $D,E$ with $D-E=1$. On the standard module for this
ordered pair there is a nonzero Jacquet functional with normalized exponents

$$
(E+q/2,\ D+q/2,\ E-q/2,\ D-q/2)
$$

which vanishes on the image of $E_{10}$. These are the exponents in
`adjacentExponents`. The root equation in `RootFunctional` has power one.

The construction adapts the compact calculation of `RealInterlacedMirror`
for the length-two real segment in exterior translation. The mirrored test
uses $r=0$, $m=q+1$ and gap $k=1$. Start with `exists_flat_CA` at position
zero. At position one use `exists_tail_mult` for $B=q-1$ with nonzero value
at $-q$. At position two the exponent difference is one and the parity is
odd, so the generic multiplier has no zeros. The two crossings move the
exponents into the order $(D+q/2,E+q/2,E-q/2,D-q/2)$.

`realDoubleWallLanding` gives vanishing of all middle Fourier modes of
absolute value below $q$ on the compact group. Hence `realDoubleWallSigns`
can change the middle signs and apply a binomial multiplier to the first
pair. To verify its nonvanishing hypothesis, `adjacent_test` uses the two
columns `vA,vB` of `RealInterlacedMirror` and `exists_test_of`. The first
rotation has only the two modes $\pm m$ on this test. `main_value` applies
with `coeff_kappa_CA` and `coeff_rot0_CA`, since $r+m=q+1$ makes the required
vanishing follow from the middle Fourier condition. The last crossing swaps
the first two exponents and imposes the first-order root equation.
