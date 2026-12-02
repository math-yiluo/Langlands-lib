# The strict-local sections test for étale local acyclicity

The restriction map from a geometric stalk to sections on the strict henselization is an isomorphism. The proof of `isIso_strictLocalRestriction` uses the residue field description to give the strict henselization a geometric point over its closed point. Evaluation there is an isomorphism by the strictly henselian sections lemma. The characterization of strict-local restriction by the pointed étale neighbourhoods identifies the restriction map as the inverse of the composite of evaluation and the stalk comparison.

In `isLocallyAcyclicAtRelative_iff_strictLocalSections`, the degree-zero map is the restriction isomorphism followed by pullback of global sections and the comparison for composing inverse images. Cancelling the two isomorphisms gives the sections test. The inverse-image comparison also identifies the two positive-degree cohomology groups. A specified equality for the image geometric point lets the test use a common strict henselization for several source points.

The local acyclicity test and strictly local evaluation use the definitions and results in [Stacks Project, Definition 59.93.1](https://stacks.math.columbia.edu/tag/0GJP) and [Lemma 59.55.1](https://stacks.math.columbia.edu/tag/03QO).
