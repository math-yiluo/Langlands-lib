# Finite separation by a smooth invariant multiplier

`DiscretePowers.Representatives.finite_filter` treats a finite set of labels for distinct Hermitian orbits under a finite group of linear isometries. For a specified label $\omega$, possibly outside that set, there is an invariant smooth test with support in some ball of positive radius. Its Fourier–Laplace transform is nonzero at $z_\omega$ and zero at the representatives of every other label in the set.

This is an auxiliary construction for Arthur, *A stable trace formula III*, §4, Proposition 4.2 (pp. 45–53). The separation argument on pp. 48–49 and 53 uses the strip in Lemma 4.1. The finite construction here is useful when the radii retained after truncation see only finitely many orbits. It places no uniform bound on the real parts of the whole family. It gives no uniform bound on the support radius or the transform as the finite set varies.

The proof starts with `HermitianStrip.peak` at the target. At each insertion of a distinct label $\kappa$, take a strip of width the maximum of the two real-part operator norms. A new peak $a$ there has value one at the target and a value $b$ of modulus strictly less than one at $z_\kappa$, by orbit separation. For the previous test $g$, `BoundedTest.convolution_sub` gives the support bound and transform of `Multiplier.orbitFactor a b g`, with
$$
  a * g - b g, \qquad (\widehat a-b)\widehat g
$$
as test and transform respectively. This preserves the old zeros and nonvanishing at the target, adds the new zero and increases the support bound by the radius of $a$. The transform formula follows by integrability of the compactly supported integrands and the convolution identity.
