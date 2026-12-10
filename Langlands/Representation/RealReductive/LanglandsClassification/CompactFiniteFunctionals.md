# Compact-finite functionals on Harish-Chandra vectors

`CompactFiniteFunctionalsStatement` concerns an admissible Hilbert representation
whose maximal compact action preserves the inner product. Write \(X\) for its
Harish-Chandra space. If a complex-linear functional on \(X\) vanishes on a
compact-stable subspace \(U\) of finite codimension, it has the form
\(x\mapsto\langle y,x\rangle\) for some \(y\in X\), with the inner product linear in
the second argument.

The proof `compactFiniteFunctionals` lets \(L\) be the Hilbert-space closure of
\(U\). By `topologicalClosure_map_comap_eq`, the closure intersects \(X\) in
\(U\). Thus the orthogonal projection \(X\to L^\perp\) has kernel \(U\). Its image
is dense by density of \(X\) and continuity and surjectivity of the Hilbert-space
projection. The image is also finite-dimensional, hence closed, so the
projection identifies \(X/U\) with \(L^\perp\). Riesz representation on
\(L^\perp\) gives the vector \(y\). Compact stability of \(L\) and unitarity of
the compact action imply compact stability of \(L^\perp\), so its finite dimension
makes \(y\) compact-finite. Admissibility identifies the compact-finite vectors
with the Harish-Chandra space.

The closure identity is Knapp, *Representation Theory of Semisimple Groups*
(1986), Corollary 8.10, printed p. 212. The projection and Riesz argument
derives the functional statement from that identity.
