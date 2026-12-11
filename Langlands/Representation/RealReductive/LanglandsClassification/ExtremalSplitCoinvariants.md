# The extremal split-character quotient of ordinary coinvariants

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, Chapter IV,
Lemma 3.4 and Theorem 4.11, use the restriction of an extremal
ordinary minimal exponent to the split component of a standard
parabolic. `GKModule.extremalSplitCoinvariants` implements this
step when the minimal coinvariants are finite-dimensional and nonzero.

The projection from parabolic to minimal coinvariants intertwines
the split action on the standard face. The half-sum of roots on
the face is the restriction of the minimal half-sum, so the scalar
quotient for a minimal exponent gives a scalar quotient with its
normalized restriction. Applying the chamber projection argument to
the finite spectrum selects the exponent and its standard face.

Given a surjective covariant map with that split character to a
zero Levi module, the proof composes it with the projection onto
the scalar quotient for an ordinary minimal exponent of the zero
Levi module. This composite kills the zero Levi nilradical images,
so the split-character criterion in stages descends it to the
original minimal coinvariants, where it is still nonzero. Its
exponent is the joined exponent, and the extremal inequality
therefore gives nonnegative real part for the zero Levi exponent
on its closed positive chamber.
