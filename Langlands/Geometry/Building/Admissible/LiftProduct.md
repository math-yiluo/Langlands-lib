# The lift of a quotient as a product projection

The simply connected cover of the source is a finite product of almost-simple factors.
Let \(N\) be the subproduct of factors the lift kills and \(A\) the complementary
subproduct. The product maps split the source as \(N \times A\). Replacing a point
of the source by its \(A\)-coordinate changes it by a point of \(N\) on every test
scheme. The lift kills this change because the killed factors generate \(N\).

The induced map from \(A\) to the target of the lift is surjective and is
monic on each factor by the lift condition. The factorwise monomorphisms make
the kernel central by `isCentralIsogeny_piHom_of_surjective`, which also gives
finiteness and faithful flatness. Since the target is simply connected, this
central isogeny is an isomorphism. The resulting product presentation makes the
original lift the projection onto the target.

This is the algebraic factorization in the proof of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition 14.1.1, printed
pp. 493–494. The pair covers the empty subproducts as well.
