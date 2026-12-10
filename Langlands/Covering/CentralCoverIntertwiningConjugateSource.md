# Rational source conjugation of the covering intertwining operator

Let \(s\) be a rational point with covering lift \(b=\sigma(s)\).
`CoverIntertwiningConjugateSourceStatement` compares the normalized operator
for a source parabolic \(P\) with the operator for a presentation \(P_1\) of
its conjugate by \(s\). The parabolic map \(f\colon P_1\to P\) identifies the
embeddings after conjugation, the Levi maps commute with the given Levi
isomorphism, and the conjugated radical has the same all-test image as the
radical of \(P_1\). The compact, the target parabolic and the lift of the
target radical are fixed.

The new Weyl representative is \(ws^{-1}\). The parameter restricts along
\(f\), and the section \(e\mapsto\phi(b^{-1}e)\) replaces \(\phi\). The
new operator is the old operator multiplied by the source height power
of \(\pi(b)\) for \(P_1\) at the restricted parameter.

`coverIntertwiningConjugateSource` uses conjugation of the adelic image
of the source radical to identify the stabilizer subgroups of the target
radical. The quotient measures and representatives then coincide. The
new representative inserts \(b\) on the left of the old argument of
the twist. Left translation cancels \(b\) in the section, while
`AdelicEisensteinConjugateParabolicHeight` gives the scalar factor in the
height. Restriction of characters identifies the two target Weyl parameters.
