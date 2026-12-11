# Vanishing of the Fourier coefficients on the ρ-cover

`cartanFourierVanishing` applies the Cartan Fourier coefficient formula to
a fixed Schwartz function with vanishing tempered character pairings and a
smooth extension of its invariant integral. The formula supplies
integrability of the extension and the vanishing for even characters and
for genuine characters with a negative imaginary stabilizer after
transfer. In the remaining case, each pairing in the spectral sum
vanishes by realizing its regular character in the universe of the given
pairing hypothesis.

The proof views each circle-valued Fourier character as a homomorphism
into the complex units. Its Fourier coefficient then uses the same
integral as in `CartanFourierCoefficientStatement`.

This is the coefficient step in the separation argument of Arthur,
*A theorem on the Schwartz space of a reductive Lie group* (1978),
Theorem 2 and its Corollary, p. 388. The coefficient formula uses
Shelstad (1979), Lemma 5.3, pp. 40–41, and Bouaziz (1994),
Corollary 3.3.2(c), p. 582.
