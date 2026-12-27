# The kernel of forgetting the frame

Fix a field-valued parameter and a mark as in
[FrameKernelQuotient](FrameKernelQuotient.md). Assume that evaluation at
the mark is injective on all tests. Let $q:M\to Q$ be a
`Framing.FrameKernelQuotient`, where $M$ is the marked group.
Given an unframed Picard representation $P$, the homomorphism
[`projectionHom`](FramedClassProjection.md) takes a framed class to its
unframed point in $P$. For every test $T$,
`FrameKernelQuotient.kernelEquiv` identifies $Q(T)$ multiplicatively with
the kernel of this homomorphism. `kernelEquiv_natural` expresses
compatibility with pullback.

This is a sheaf calculation for the rigidification of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.5.6 and Proposition 4.5.7,
pp. 62–63. It assumes the indicated quotient and representation.

1. The class of the trivial torsor with universal frame over $M$ agrees
   on any two maps to $M$ with equal image in $Q$. Indeed, their ratio
   lies in the kernel of $q$, which also kills the difference of classes.
   By [descent of framed classes](FramedDescent.md) along the singleton
   fppf cover $q$, this class comes from $Q$. Pulling it back defines
   `point`, and `point_q` recovers the original framed classes.
2. Two points of $Q$ lift simultaneously to $M$ on the intersection of
   their covering sieves. Checking there proves that `point` is injective,
   multiplicative and has trivial projection to $P$. The equalities
   descend by separatedness of the corresponding sheaves.
3. Every class with trivial projection is
   [locally a change of frame](FramedClassKernel.md), hence locally in the
   image of `point`. Injectivity forces these local lifts to $Q$ to agree
   on overlaps. The scheme $Q$ is an fppf sheaf, so they glue. Separatedness
   of framed classes identifies the image of the glued point with the
   given class.
