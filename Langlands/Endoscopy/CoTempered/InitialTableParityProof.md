# Comparing the lengths at a tempered key

`initialTableParity` proves [the length and support comparisons](InitialTableParity.md). First take indices for the two entries of the multiset at a tempered key. Exchange the special linear factors in a representative of the parameter. The resulting parameter is co-tempered. The packet coordinates and field models give trace independence by `starCatalog`, so `swapLabels` identifies the good indices with the good indices at the exchanged key.

Every exchanged block under consideration thus belongs to the new multiset and has good type there. Its Deligne factor is trivial by `StarFieldModels.first_trivial`. Thus the first factor has the same image on the norm graph as on its full domain. The Weil representation remains irreducible, as recorded by `StarFieldModels.weilBlock`, and `temperedLabels` uses the name of its actual Weil class. The default name can be arbitrary. Since the two entries have the same name, injectivity gives equal Weil classes.

The lengths $n$ and $m$ in the labels are the Arthur dimensions after exchange. The two good blocks have the same group sign $\varepsilon$. The signs on their common irreducible Weil class are therefore $\varepsilon(-1)^{n-1}$ and $\varepsilon(-1)^{m-1}$. Uniqueness of this sign gives the equivalence of evenness in `StarFieldModels.even_iff`. As both residues are zero or one, $n\bmod 2=m\bmod 2$.

The remaining conclusions use the extra swap hypothesis for blocks of Arthur length one and the trace hypothesis on cuspidal support. By `initialParity`, a common infinitesimal constituent permits transfer of the sign of an invariant pairing between tempered blocks. The isomorphisms `M.move` agree with the ground Weil coordinates by `M.agrees`.

With these coordinates, `InitialSupport.good_of_code` shows that another tempered label of the same representation has empty bad part, even if its key differs. Finally, the second conclusion of `initialSupport` applies the same parity transfer to standard data for the duals. The given group sign comparison and tempered coverage yield a good tempered label for the residual representation, as required by `InitialLanglands.Supported`.
