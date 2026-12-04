# Restricting coinvariant relations to invariant subspaces

The module `Langlands.Representation.Jacquet.RelationsRestriction` collects four
facts about the relation submodules `Jacquet.Localization.relations ρ U 1`, the
span of the vectors \(\rho(u)v-v\) for \(u\in U\).

- `isSmooth_quotient`: a quotient of a smooth complex representation by an
  invariant subspace is smooth. A vector of the quotient is the class of a vector
  of the representation; its open stabilizer also fixes the class.
- `mem_inf_sup_relations`: let \(U\) be a limit of compact subgroups of a
  topological group \(H\) (`IsLimitOfCompactSubgroups`), \(\rho\) a smooth complex
  representation of \(H\) on \(W\), and \(A, C\) invariant subspaces. If
  \(y\in A\) lies in \(C+R_U(W)\), then
  \[
   y\in (A\cap C)+R_U(A),
  \]
  where \(R_U(A)\) is the relation submodule of the restricted representation on
  \(A\), mapped into \(W\). The proof applies left exactness of
  \(U\)-coinvariants (`Jacquet.Localization.map_injective_of_smooth`, with trivial
  character) to the injective intertwiner
  \(A/(A\cap C)\to W/C\). The class of \(y\) in \(W/C\) is a relation, because a
  surjective intertwiner maps relations onto relations
  (`relations_map_of_surjective`). Injectivity makes the class of \(y\) in
  \(A/(A\cap C)\) a relation, and lifting it to \(A\) gives the decomposition.
- `exists_sub_mem_relations_of_iso`: if \(z\) acts on a representation \(X\) by a
  scalar \(\kappa\) modulo \(K\)-relations, \(\rho_X(z)x-\kappa x\in R_K(X)\) for
  all \(x\), the same holds on any isomorphic representation.
- `relations_le_relations_comp`: for a homomorphism \(e:H'\to H\) and subgroups
  \(K\le H\), \(K'\le H'\) with \(K\subseteq e(K')\), the \(K\)-relations of
  \(\rho\) are \(K'\)-relations of \(\rho\circ e\).

## Provenance

These are elementary consequences of the definitions together with the
Library's left exactness of character localization for limits of compact
subgroups (Bernstein–Zelevinsky's exactness of the Jacquet functor).
