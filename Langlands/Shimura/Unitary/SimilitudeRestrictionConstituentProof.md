# Irreducible constituents of the restriction to the unitary group

`similitudeRestrictionConstituent` proves
`CentralSimpleUnitaryData.SimilitudeRestrictionConstituentStatement`. Its
groups are the actual local similitude points \(G(\mathbf Q_p)\) and the
local unitary scheme points \(U(\mathbf Q_p)\), with \(j\) the unitary
inclusion. The statement formalizes the local restriction argument in
Clozel's comparison of automorphic representations. [Clozel,
*Représentations galoisiennes associées aux représentations automorphes
autoduales de \(GL(n)\)*, §5.2, Lemme 5.6 and the comparison following
(5.17), pp. 137–138](https://www.numdam.org/articles/10.1007/BF02699257/).

The finite-dimensionality over \(\mathbf Q\) needed for the local group lemmas
follows from the unitary datum via `finite_rat`.

`isAdmissible_unitaryLocalRestriction` proves admissibility of \(\pi\circ j\).
Continuity of \(j\) gives smoothness by pullback. Admissible Schur's lemma
gives a locally constant character of the center acting by scalars on
\(\pi\). Its pullback along the continuous scalar map has open kernel
\(B\subset\mathbf Q_p^\times\). For any open subgroup
\(K_0\subset U(\mathbf Q_p)\), the image of \(B\times K_0\) under
scalar–unitary multiplication is an open subgroup \(L\) of \(G(\mathbf Q_p)\).
The scalars in \(B\) act trivially, so every \(K_0\)-fixed vector is
\(L\)-fixed. The inclusion of fixed-vector submodules gives finite
dimension by admissibility of \(\pi\).

The image \(N=j(U(\mathbf Q_p))\) is the normal multiplier kernel.
The join of \(N\) with the center contains the finite-index scalar–unitary
subgroup. With the scalar action of the center, the finite-index Clifford
theorem `finite_irreducible_restriction` supplies a finite family of
irreducible subrepresentations of \(\pi|_N\) whose subspaces span the
whole representation. The same subspaces carry the pullback actions
along the surjection onto \(N\), so they are irreducible for the unitary
group.

If the given intertwiner vanished on each member of this family, then its
linear kernel would contain their span, and the intertwiner would vanish.
Choose a member on which it is nonzero. Its restriction there is injective
by irreducibility. The chosen subrepresentation is admissible by its
inclusion into the admissible unitary restriction. The identity map on
the chosen subrepresentation supplies the surjection in
`KottwitzUnramified.IsSubquotientOf`.
