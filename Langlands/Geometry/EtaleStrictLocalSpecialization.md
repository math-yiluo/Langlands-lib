# Equivariant specialization of locally constant section diagrams

For two points over a model that factor through the same strictly henselian local spectrum, each restriction identifies the section diagram on the lift with the section diagram at the point. Here the coefficients are finite locally constant étale module sheaves, and the sources of both points are strictly henselian local spectra. The isomorphism `strictLocalSpecializationIso` inverts the first restriction and composes it with the second.

An endomorphism over the model on the common lift gives compatible actions on both section diagrams whenever the two restriction maps commute with the corresponding point endomorphisms. Both equivariance squares follow from the composition law for `modelSectionsPullback`. Canceling the first restriction then gives `strictLocalSpecializationIso_equivariant`.
