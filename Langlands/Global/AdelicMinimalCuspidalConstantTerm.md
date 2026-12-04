# Cuspidality of a minimal nonzero constant term

`NonzeroCuspidalConstantTermStatement` concerns a standard parabolic
quotient over a number field. It starts with an automorphic function
whose moderate growth is measured using the supplied closed matrix
embedding and that has a nonzero proper standard constant term. It gives a proper standard constant term
that is nonzero, automorphic on its parabolic quotient, and cuspidal
along the resulting Levi in the sense of `IsCuspidalAlong`.

`exists_nonzero_cuspidalConstantTerm` minimizes the number of simple roots of the Levi among
nonzero proper constant terms. A strict smaller index has fewer
roots, so its constant term of the original function vanishes.
Transitivity identifies this with the smaller constant term of the
chosen function. The constant-term automorphy theorem gives the
automorphy assertion for the chosen index.

The minimality argument applies the transitivity of constant terms
in Bernstein–Lapid, *On the meromorphic continuation of Eisenstein
series*, §6.2, p. 201
(`bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`)
to a least Levi index.
