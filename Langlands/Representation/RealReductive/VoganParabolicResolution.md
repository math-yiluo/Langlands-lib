# Projective restriction to a theta-stable parabolic

This internal consequence of `VoganCoinductionExact` and
`VoganIntermediateResolution` supplies projective tests on the parabolic
pair for the comparison in Vogan, *Representations of Real Reductive Lie
Groups* (1981), Theorem 6.6.15, printed pp. 420–421.

`TestResolution.restrictAlong` keeps the underlying vector spaces and maps,
so exactness is preserved along any geometric pair map. For the inclusion
of the parabolic pair in the intermediate pair we also prove preservation
of the projectivity test, with source universe `max u w` and test universe
`max u w z`, where the Lie algebra has universe `u`.

First, to lift a map with image in the range of an intertwiner, one can
restrict both codomains to the image module. This reduces the test to lifting
through surjections. For a surjection $p:V\to W$ on the parabolic pair, use
adjunction to lift $p$ composed with the counit at $V$ to a map $q$ between
the coinduced modules. The counit square commutes, and `Coinduced.surjective`
gives surjectivity of $q$. Transfer the given map to $W$ across the adjunction,
lift through $q$ using intermediate projectivity, then compose with the counit
at $V$. Commutativity gives the required lift.

`parabolicResolution` restricts `intermediateResolution` this way. Its terms
therefore satisfy the projectivity test in the indicated universes.
