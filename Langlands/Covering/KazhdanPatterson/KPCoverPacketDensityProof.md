# Density of a selected sum of covering trace weights

`kpCoverPacketDensity` proves `KPCoverPacketDensityStatement`. The argument uses a single Lie group atlas to choose the labelling. The general linear group at infinity is of inner type, and the pure archimedean subgroup is a finite central cover. The lifted exponential atlas therefore has the Harish-Chandra property by `kpCoverHarishChandra`. Apply `kpArchCentralLabels` in that atlas.

The intermediate theorem `kpCoverPacketDensity_of_central` works with a prescribed labelling satisfying the integrated central equations in any one Harish-Chandra atlas. It requires no choice of weak eigenvalues.

Fix a fibre, subfamily, bounded factors and weighted traces as in the statement. The matrix projection is a local homeomorphism. The change-of-atlas argument from `KPArchRegularGraphProof` sends smooth compact tests in either atlas to the same underlying functions in the other atlas. This preserves integration in every representation, directly from the Bochner integral. Pull the weighted linear functionals back to the lifted atlas, including the label indicator in the scalar multiplying each irreducible trace.

For a central enveloping element, the scalar equation on the integrated label action is preserved by composition with the two fixed bounded operators and extension by zero. It is also preserved by every diagonal trace weight. Indeed, for a closed summand in the given family this follows from the trace-class ideal property for compressions and homogeneity of the trace. The weight is zero elsewhere. The hypothesis identifying the selected weights thus gives the common central equation on the pulled-back functionals, including any zero terms.

Apply `kpArchTraceDensity` using these equations, the individual irreducible trace expressions and testwise summability. For any test in the original atlas use the identical function in the lifted atlas to get the asserted sum formula with the same locally integrable density.
