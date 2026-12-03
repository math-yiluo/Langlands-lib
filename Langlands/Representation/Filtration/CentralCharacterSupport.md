# Central characters of invariant subspaces

Let \(A\) be a representation of a group \(G\) over an infinite field \(k\), with a finite invariant filtration whose successive quotients carry pairwise distinct scalar characters of the center of \(G\). `centralGradedProjection` projects onto a central character space, then identifies it with the corresponding graded quotient. Its restriction to that character space is an equivalence, so the projection is surjective.

Fix a set of permitted indices and an intertwiner into \(A\) whose composite with each graded projection outside this set is zero. Its range is the sum of its intersections with the character spaces by `splitting_of_distinct_centralCharacters`. Each excluded intersection vanishes because the graded projection is injective on that character space. Thus the range lies in the sum of the permitted character spaces. If the intertwiner is injective and the source is nonzero, a nonzero vector in one of these intersections gives a central eigenvector in the source.

At any chosen central element, a polynomial vanishing at all permitted character values annihilates the image and hence the embedded representation. The argument applies the polynomial to each permitted character space and transports the resulting zero map through the injective intertwiner.
