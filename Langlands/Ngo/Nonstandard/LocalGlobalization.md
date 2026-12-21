# Local globalization input for the nonstandard fundamental lemma

The implication `nonstandard_of_supported_products` specializes [descent from supported products](SupportedProduct.md) to every [local pair](LocalPair.md) of [the nonstandard fundamental lemma](FundamentalLemma.md). This formalizes the direction from the good open to Ngô, *Le lemme fondamental pour les algèbres de Lie*, Theorem 1.12.7, in §§8.8.3–7.

For each pair $P$, `LocalPair.HasSupportedProducts` requires the following data.

* Integral models of both stabilizers, Picard presentations of both Lie orbit problems and scheme models of these actions over the specified finite field.
* Fixed-field conditions for the two Frobenius actions and bounded models whose neutral integral points give the respective kernels in the lattice presentations.
* In every sufficiently large positive degree $n$, a pair of global product presentations for the chosen local actions over an extension of degree $n$. Its `TracePair.Realized` condition supplies stable fiber identifications at a common point and the support and transverse data for the global complexes.

The proof unpacks this input at $P$ and uses the prime, common twisting, paired isomorphism and generic regularity fields of $P$. The supported product comparison supplies the stable traces needed for descent. The result is the full identity for all compatible Haar measures at $P$. The construction of the input for every pair remains a hypothesis. The implication does not establish the unconditional theorem.
