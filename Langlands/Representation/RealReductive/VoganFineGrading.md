# Grading bounds for all fine compact labels

For any theta-stable datum, `gradingLabel` chooses a fine label in the imaginary projection of the inducing principal series. The normalized induction is nonzero since the inducing character space is nonzero. The imaginary parameter estimate applied to the identity embedding gives a compact type satisfying the grading bound. This type is fine by `fine_of_grading`. Evaluation at the identity on the compact picture, via `CharacterEvaluation.exists_eigenvector`, recovers an inducing character vector, so this is a label.

`MeetsGradingBound.pullback` transports the grading estimate across an equivalence of differentials compatible with Lie automorphisms of the compact and ambient algebras. Mapping both adjoint eigenbases preserves their eigenvalues, the ambient automorphism preserves the derived algebra, and the linear equivalence sends a nonzero eigenvector to another with the same eigenvalue.

`IsFineCompactLabel.meetsGradingBound` applies this transport to the comparison with `gradingLabel` obtained in `VoganMatchedOrbit` and `VoganPhaseDifferential`. Thus the bound with small indexing types holds for every fine label for the datum, including labels realized on spaces in other universes.
