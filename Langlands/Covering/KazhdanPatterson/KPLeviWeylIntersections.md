# Minimal permutations and standard Levi intersections

Two ordered coordinates of \(\operatorname{GL}_r\) lie in one
standard block exactly when every simple root between them lies
in the indexing root set. This describes refinement of the blocks
and entry membership in the standard Levi, parabolic and radical.
The entries of a permutation conjugate are read at the corresponding
permuted pair of coordinates.
The adjacent coordinates of a simple root are `rootLow` and
`rootHigh` from `CoverRootCombinatorics`.

A minimal representative increases within each source block, and
its inverse increases within each target block. `BlocksInto I J w`
asks that \(w\) carry each source block inside a target block. In
this case each image block is an interval by the two monotonicity
properties. The endpoints of its adjacent pairs give
`conjugateRoots I w`, a subset of \(J\) of cardinality \(|I|\).
The resulting block partition describes the entire conjugated
source Levi. The matrix membership tests also identify the target
parabolic intersection and its radical inclusions.

`vanishingRoots I J w` keeps those adjacent source pairs contained
in a single target block after applying \(w\). If a source block is
split across target blocks, at least one of its adjacent pairs is
omitted. For an upper radical entry within that source Levi, between
different refined blocks, its two images lie in different target
blocks in increasing order. This shows that the corresponding
relative source radical conjugates into the target radical.

`exists_minimal_doubleCoset_in_levi` obtains the linear relative
Bruhat decomposition from the ambient one. A representative for an
element of \(M_K\) lies in \(P_K\), and a permutation matrix in
\(P_K\) preserves the \(K\)-blocks. Projecting the parabolic factors
to \(M_K\) gives the relative factorization. Bruhat uniqueness then
recovers \(v=a w b\) with \(a\in W_J\), \(b\in W_I\) when the inverse
permutation matrices of \(v\) and \(w\) share a parabolic double coset. If \(v\) conjugates
the two Levis onto each other, `conj_levi_of_weyl` cancels the
parabolic Weyl factors to show that \(w\) does too and that the
matrix of \(w^{-1}v\) belongs to \(M_I\).

The block calculations implement the type A intersections of
Bernstein–Zelevinsky §§2.11 and 6.3–6.4. The retained source location
and fingerprint are recorded in
[Cuspidal geometric lemma inside a covered standard Levi](KPLeviCuspidalGeometricLemmaProof.md).
