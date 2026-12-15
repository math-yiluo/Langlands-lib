# Rational Levi actions on Wigner tests

`frameWignerLevi` acts on the space of frame Wigner tests by sending
$f(x)$ to $f(xt^{-1})$ for a rational unit $t$. The algebra is finite
dimensional and simple over the rationals, and the distinguished level
is a unit. `frameWignerCovariant_levi` gives covariance of the absolute
Wigner value under this permutation and the phase permutation
$(x,y)\mapsto(xt,y\sigma(t^{-1}))$.

This action realizes the diagonal factor of `HermitianLeviReduction`
on the tests in `HermitianWignerPermutations`. Cyclicity of trace and
the inverse identities show that the two right multiplications preserve
the polar pairing together. Right multiplication permutes the rational
lattice, hence preserves the Haar normalization by its fundamental domain.
Changing variables in the Fourier and Wigner integrals gives the two
transformation formulas, using `phaseWigner_change` for the latter.

Pullback preserves the box bound since the inverse real multiplication
has a linear norm bound and the inverse finite multiplication sends a
compact set to a compact set. Applying this to the function and to its
Fourier transform gives the test condition by `isFrameWignerTest_of_fourier`.
