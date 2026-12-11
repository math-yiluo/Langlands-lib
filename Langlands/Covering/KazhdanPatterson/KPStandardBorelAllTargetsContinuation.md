# Continuation from the standard Borel to every target

`kpStandardBorelAllTargetsContinuation` derives continuation to an arbitrary
target presentation from continuation for permutation representatives with
standard Borel source and target. The two continuations use the same domain in
the character parameter space of the standard Borel source.

The split torus Levi of a target is rationally conjugate to the diagonal Levi,
compatibly with the target parabolic and the image of its radical.
`splitTorusLeviProjectionComparison` compares the target retraction with the
standard projection. `coverIntertwiningConjugateTargetPresentation` compares the
normalized integrals, and `kpCoverBorelWeylRepresentative` replaces the
conjugated Weyl representative by its permutation. The rational translation
changes the scalar evaluations by an exponential of a complex linear form in
the source parameter. This exponential preserves meromorphy and holomorphy on
the given domain.

The target section is translated back with the inducing character and the
covering subgroup of the original target presentation. Restriction along the
parabolic isomorphism identifies the two half-modulus characters, so the
translated section obeys the required inducing law.
