# Signed faces on terminal quotients

`SignedQuotients` records signed degrees in a category of smooth-representation-valued functors, with pointwise surjective natural projections whose kernels are the images of the incoming arrows. `SignedDegrees.incoming` takes the zero map in degree zero.

For natural component maps into a face that commute with the transitions, `SignedQuotients.faceDesc` gives a natural map of the retained quotients in degrees $k$ and $|J|-|I|+k$, where $I$ embeds in $J$. `π_faceDesc` computes it on representatives. `inc_π_faceDesc` computes it on one summand by composing the term map and the target inclusion and projection, multiplied by the orientation coefficient.

The degree map followed by the target projection kills the source incoming arrow. For positive degrees this follows from commutation with the differential and the target kernel identity. The map factors objectwise through each surjective projection by lifting a linear map with kernel containment. Surjectivity gives equivariance and naturality of the factors. The operation `pre` precomposes the data with a functor, while `post` applies an exact additive complex-linear functor to the data, using preservation of middle exactness and surjectivity.

These are internal functorial calculations for comparing the quotients that occur in AGIKMS Appendix B.1–B.2.
