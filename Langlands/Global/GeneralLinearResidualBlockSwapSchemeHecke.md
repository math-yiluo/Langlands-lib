# Local sections of the standard two-block family

For two unordered Satake spectra, `blockSwapLocalSpectrumTuple` chooses orderings by `Eigenvalues.ofTuple_surjective` and transfers them to the two-block line coordinates. Its specification recovers the original multisets on both blocks.

`hasBlockSwapLocalSections_of_spherical` gives `HasBlockSwapLocalSections` for the group-scheme section of a cuspidal pair. It uses a spectral presentation of the first realization and one of the dual of the second, with irreducible admissible components at the place. The place must avoid the exceptional sets of both presentations and of the spherical section. The tuple is the one above, and the cardinality is that of the local residue field.

`blockSwapSchemeSection_parameterTwist` transports the parameter through the standard parabolic isomorphism by `parameterTwist_restrict_of_comp_eq` and compares the heights by `heightPower_eq_schemeHeightPower`. Naturality of the general linear group coordinates shows that a trivial component remains trivial in the matrix model. `adelicHomeomorph_ofPlace` identifies the two insertions of a local matrix. These comparisons reduce the assertion to `isTwoBlockLineSection_twisted`, which holds at every complex parameter, so zero suffices as the lower bound in the half-plane assertion.
