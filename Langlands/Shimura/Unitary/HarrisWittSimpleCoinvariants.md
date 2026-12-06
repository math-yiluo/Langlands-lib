# Simple Levi quotients of the Harris positive coinvariants

For the Harris matrix pair in Witt coordinates,
`exists_harrisWittSimpleCoinvariantCharacter` takes an irreducible
complex Lie representation with the pair compatibility and a prescribed
scalar action of the enveloping centre. It gives a simple
finite-dimensional quotient of the positive coinvariants, together
with its Levi central character.

The scalar action on the trace Casimir gives nonzero finite-dimensional
coinvariants by `harrisWittCoinvariants_finite_nontrivial`. The quotient is
the one furnished by `exists_irreducibleLieQuotient` for the descended
Levi action. The parabolic centre congruence yields a scalar action on
the coinvariants, which survives passage to this quotient. Comparing
that action with the central character and using that the quotient is
nonzero gives membership in `characterFibre`. For a fixed prescribed
centre action, `harrisWittCenterProjection_finite_characterFibre` gives
finiteness of this fibre.

This is the simple inducing quotient in the finiteness argument through
positive coinvariants. For the use of inducing modules and their
infinitesimal characters in the classical finiteness theorem, see Nolan
R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, §5.5.6,
pp. 155–156.
