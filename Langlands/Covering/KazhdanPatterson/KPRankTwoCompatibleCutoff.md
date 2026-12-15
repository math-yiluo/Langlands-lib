# A common maximal compact for the cutoff and truncation formulas

`CompatibleBorelCutoff` expresses the Borel expansion for the standard representation of $\mathrm{GL}_2$ using the compact subgroup and Iwasawa decompositions indexed by the finite root subsets in Arthur truncation.

`rankOneCutoff` gives `MinimalCutoffExpansion` for any maximal compact subgroup admitting the standard Iwasawa decompositions, when the minimal parabolic has exactly one relative simple root. Indeed `simpleRoots_singleton` identifies the ambient simple roots with the same singleton. The empty and full subsets exhaust the standard indices. Thus `discrete_orthogonal_of_two_parabolics` supplies the packet span required by `minimalPlancherel`, and `minimalCutoffExpansion` gives the cutoff formula.

`familyIwasawa` translates the finite subsets used in Arthur truncation into the sets indexing the standard parabolic family. Filtering the finite set of simple roots by membership in a given index recovers precisely that index.

For the standard family of $\mathrm{GL}_2$, `borelCutoff_of_arthur` applies these results to `borelRoot` and the standard matrix representation. In particular the maximal compact and simultaneous Iwasawa conditions supplied by `exists_truncationEstimate` suffice for this expansion. The conclusion concerns the cutoff formula and leaves the comparison of the two truncations separate.
