# Local form of the cameral normalization

`MatchesAt` is the character formula for the twisted comparison at a single toral lift. It relates a point of the descended stabilizer and a point of a group with evaluation, using the split comparison in every affine presentation. `Agrees` requires this formula after every restriction of the parameter, for lifts whose outer frame is the restriction of the specified frame.

Agreement is preserved by restriction and implies the formula at the original test by using the identity restriction. In a given affine presentation, the ambient group element determines the split stabilizer point by injectivity of `underlying`. Hence `MatchesAt` determines all evaluated characters on an affine test, using the existence of a presentation and surjectivity on characters of the root datum equivalence. For an evaluation realizing the root subgroup, `Evaluation.IsRoot.affine_ext` then gives uniqueness of the point satisfying `Agrees`.
