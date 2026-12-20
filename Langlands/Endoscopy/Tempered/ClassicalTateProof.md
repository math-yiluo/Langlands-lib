# Substitution of the central Tate factors

`Langlands.Endoscopy.Tempered.classicalTate` proves `ClassicalTateStatement`.
The comparison is the substitution of the identity on p. 190 of
[AGIKMS, Appendix D.5](https://arxiv.org/abs/2410.13504v3) in the
calculation for the endoscopic patterns on pp. 193–195.

Apply `LocalFactor.PadicAbelian.quadraticEpsilon` to
`LocalClassField.hilbertQuasicharacter b`. Its complex value is definitionally
the cast of the Hilbert symbol, so the comparison applies with the given
character and measure for every $b$. At $b=1$ the scaled additive character
is $\psi$ itself. The index is nonzero, hence its quotient by itself is one.
The trivial constituents therefore contribute one, and the remaining power
of the quotient is precisely `CartanLines.epsilonProduct`.

Rewrite all three Tate products by this equality. The last conclusion of
`classicalWeil` for the supplied endoscopic pattern and the two coordinate
identities now gives the required cancellation.
