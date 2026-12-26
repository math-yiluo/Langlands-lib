# Rational class coordinates for a matching row

The component description of real K-space transfer in Mœglin and Waldspurger, volume 1, I.1.11 and I.2, leads to a finite set of columns in each matching row. The class coordinates here relate the columns to the rational classes entering the finite inversion in I.4.9 and I.4.13.

`KDiagram.rowLocus` takes the matching locus of each component's norm data at the indicated row and forms their disjoint union. The predicate `inRow` of `KRegularRows` already specifies a choice of regular representatives. Forgetting regularity with `pointOf` gives points in `rowLocus`, and `inRow_covers` shows that every point of the locus is rationally conjugate to a chosen one. Rational conjugacy forces equality of the component tags. Then `KFrame.rational_iff` reduces uniqueness to separation in that component's `MatchingRepresentatives`. Empty component loci are allowed.

For a base point $p$, the explicit hypothesis `OverOrbit` says the whole matching locus equals the geometric orbit of $p$. Under this hypothesis `OverOrbit.classes` applies `KFrame.transversalEquiv` to the representatives. For two such rows the induced bijection `reindex` pairs exactly the rationally conjugate representatives, by `reindex_eq_iff`.

With a strongly regular model for $p$ and finite geometric outer order on its component, `coordinates` identifies the columns with `KFrame.classSubgroup` in full centralizer cohomology. The identification is unchanged by the reindexing above. `enumerate` gives the same identification for any injective enumeration of the columns. The geometric orbit hypothesis on a row is separate from any support condition on semisimple stable classes.
