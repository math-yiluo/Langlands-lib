# The standard Borel Weyl quotient in matrix coordinates

For \(\mathrm{GL}_r\) over a number field \(K\), let \(w\) be a permutation of
the indices. The rational permutation point has matrix \(P_w\) both over
\(K\) and after extending scalars to the adeles. Conjugation of an upper
unitriangular matrix by \(P_w^{-1}\) tests whether its strict upper entries
remain upper in the order given by \(w^{-1}\).

`mem_intertwiningRationalSubgroup_kpBorel_iff` identifies
\(U(K)\cap P_wU(\mathbb A_K)P_w^{-1}\) with the embedded rational plus pattern
for \(w^{-1}\) in the full upper entry model. For a rational upper matrix
the condition of being unitriangular after conjugation over the adeles is
equivalent to that condition over \(K\), since the coefficient embedding is
injective. The radical point equivalence then carries the left coset
relation across, giving `kpBorelIntertwiningQuotientEquiv`.

The plus lattice is discrete by transport from the discrete intersection in
the scheme radical. For a covolume-one additive Haar measure, pull back a
measurable transversal of that lattice along the radical matrix isomorphism.
This gives a transversal for the scheme intersection. The radical
isomorphism carries the restricted Haar measure to the restricted entry
measure, so the induced bijection carries the intertwining measure to the
discrete quotient measure of the full entry measure.

The quotient is the discrete rational-intersection version of the
intertwining domain in Bernstein–Lapid, *On the meromorphic continuation of
Eisenstein series*, §2.2. The matrix permutation and upper radical are
those of Kazhdan–Patterson, *Metaplectic Forms*, §§0.1 and II.1.
