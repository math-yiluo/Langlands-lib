# Invariant unitary Hecke characters and the cyclic norm

`cyclicInvariantHeckeNormPullback` realizes an invariant unitary Hecke
character of a cyclic number field extension as the norm pullback of a
unitary Hecke character of the base field.

The Galois product formula puts a class of norm one in the kernel of
the cyclic sum operator. `ideleClassH1Vanishing` and the cyclic
cohomology calculation express it as `σ(b) / b`. The invariant
character kills every such class. The idele-class norm is open, so
`exists_continuous_complex_character_of_open_map` descends and extends
the character through the norm. The degree power of each base class
is the norm of its inclusion in the extension. Applying the pullback
identity to this class shows that the extended character has modulus
one.

This is the character argument through the norm and cyclic cohomology
of idele classes.
