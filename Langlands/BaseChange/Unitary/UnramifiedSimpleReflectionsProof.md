# Simple reflections and conjugacy in unramified coordinates

`unramifiedSimpleReflections` combines the supporting wall construction of
`RationalBorelSimpleBase` with `UnramifiedRootDescent` and the relative Weyl
Coxeter system. The first module gives the singleton inversion set for a
simple index. The second gives simple descent from a nonempty inversion set,
then conjugacy to a simple root with the corresponding coroot and reflection.
Finiteness follows from the relative Coxeter realization and the equivalence
`relativeWeylEquiv`. Faithfulness follows from
`unramifiedRelativeWeylReflections`.

To see why each nonidentity element has an inversion, transfer it to the
relative Weyl group for a generic cocharacter presenting the Borel. Its
Coxeter length is positive and counts reduced positive relative roots sent to
negative roots. Each such root or its double occurs on the coordinate list.
By `characterCoordinates_weyl_apply`, evaluation at the presenting cocharacter
after the inverse lattice action is negative in either case. This gives the
required coordinate inversion.

`mem_simpleRelativeReflections` also identifies each coordinate simple
reflection as a simple relative reflection. All its reduced relative
inversions must give the same index. Two such roots agree, since neither can
be twice a root and doubling is injective in the coordinate lattice of
functionals. The reflection is nontrivial, so its relative length is one.
Consequently it is a Coxeter generator and belongs to the set of simple
relative reflections.

The application to scalarity is Keys (1982), §3, printed p. 399. Conjugation
must preserve the value at the rank-one translation used there. This is the
reason to keep track of the coroot in the descent argument.
