# Split similitude classes and their quotient measures

`SimilitudeModel.SplitCoefficients.stableClassRepresentatives` gives the
ordinary stable class a one-member representative family. The split conjugacy
criterion in `SimilitudeSplitNorm` identifies every member with the reference
point up to conjugacy. The same module shows that any two members of a norm
fibre are twisted conjugate. Accordingly `normFibreRepresentatives` uses a
single representative when the fibre is inhabited and the empty family otherwise.

`isClosed_normTwistedCentralizer` uses the regular centralizer transport to
identify the image of the twisted centralizer in the ambient matrix group. This
image is obtained from the ordinary centralizer by scalar extension followed by
conjugation. The ordinary centralizer is closed and scalar extension is a closed
embedding, so the resulting image is closed.

`exists_splitOrbitalMeasures` transports the Haar measure of the reference
centralizer using the supplied ordinary and norm conjugators. Commutativity of
the regular matrix centralizer implies commutativity of the reference
similitude centralizer and right invariance of its Haar measure. Its transports
are therefore right invariant, as are the normalized ambient Haar measures by
`SimilitudeSplitHaar`. The quotient-measure existence theorem for closed
subgroups then supplies compatible measures for these specified normalizations.
