# The norm-one center of a trialitarian group of type D4

Let \(G\) be simply connected of actual type \(D_4\) over a field \(F\).
Assume that the full star action has no globally fixed leaf. Then
`TitsIndexData.exists_cubic_centerNormOne_of_typeD4` identifies the full
scheme-theoretic center of \(G\) with `WeilGm.normOneTorsion F B 2` for a
cubic intermediate field \(B\) of the separable closure. This is the
two-torsion of the norm-one torus of \(B/F\).

The Cartan determinant gives four actual characters of the geometric center.
The three fundamental leaf characters are distinct, and Galois conjugation
permutes them transitively. They are nonzero because a zero character would
have a singleton orbit. Their sum is zero. Together with zero they exhaust the
character group, so the sum relation forces every character to be its own
negative.

Take \(B\) to be the fixed field of the open stabilizer of the first leaf
character. Its embeddings into the separable closure identify with the
three-element Galois orbit. The induced equivariant family of characters
generates the entire group, with exponent two and sum zero.
`WeilGm.isoNormOneTorsion_of_characters` applies the absolute character
equivalence and gives the actual isomorphism over \(F\).

This is a character-lattice proof of the trialitarian center comparison in
Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.5.
The comparison appears in the table of centers on printed p. 332 (PDF p. 342)
and is used in Proposition 6.14(2) on printed p. 334 (PDF p. 344).
