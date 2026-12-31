# Weighted decay on the uniformizer lattice

`temperedLatticeCoefficientDecay` bounds a smooth coefficient on a finite
family of noncentral standard cocharacter rays by $C\prod_a r_a^{n_a}$.
For every $t>1$ the rates can be taken positive with
$r_a^2 w_a^{1/t}<1$, where $w_a$ is the inverse radical Haar modulus on
the generator. The constants and rates may depend on both smooth inputs
and on $t$.

The geometric argument follows `RationalLatticeCoefficientDecayProof` and
`RationalCompactTranslateCoefficientBoundProof`. Choose a member of the
simultaneous basis fixing both inputs. At each standard parabolic the associated
generator is an Iwahori contraction. At the minimal parabolic all nonnegative
combinations satisfy the three conjugation conditions for multiplicative
compact compression. This gives the hypotheses on the lattice homomorphism
in `compressedLatticeCoefficientBound`.

Write $q$ for the norm of the inverse half modulus at one generator.
By `TemperedLatticeRay`, $q>1$ and the full-center exponent bound is one.
The normalized compression estimate in `ProductFactorCompression` thus gives
$q|b|\le 1$ for every compression eigenvalue $b$. As in the rate argument of
`KPTemperedSufficiency`, $|b|<q^{-1/t}$, including for $b=0$. Apply the
compressed lattice estimate with these strict thresholds. Since $w=q^2$,
each resulting rate $r<q^{-1/t}$ satisfies the claimed weighted bound.
