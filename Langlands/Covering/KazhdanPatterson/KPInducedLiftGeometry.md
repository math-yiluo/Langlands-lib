# Power fibres in the induced character formula

These are internal steps for the full group in Zou, *Local metaplectic correspondence and applications* (2023), pp. 10–11 and 13–14, Propositions 3.4 and 3.10(1). The argument uses Levi conjugacy classes in place of the fixed flags of the source.

For `power_fibre`, diagonalize the regular semisimple power over the algebraic closure. Each root commutes with the power, so becomes diagonal in the same basis. Its entries lie in finite sets of scalar roots, and their powers are distinct. Hence the roots are finite in number, and each has separable characteristic polynomial.

For each choice of a conjugator taking the power into the Levi, `fibreEquiv` uses the regular centralizer inclusion to identify the roots with independent choices of roots in the blocks. `root_classes` checks that the same conjugators work for a whole Levi class system. Taking powers gives nonrepetition. To show exhaustion, first conjugate the powers by a Levi element. The two conjugators giving the same power then differ on the right by a centralizer element, which again lies in the Levi.

`weight` applies the block factorization of the Weyl discriminant and cancels the square root of the relative discriminant, nonzero by regularity. `normalization` uses the sum of the block sizes and positivity of the local degree factors to cancel the constants of (3.2) with the multiplicity ratio of Corollary 2.4. `root_sum` converts a conditional finite sum to a sum on a finite subtype. `assemble_sum` multiplies the block relations, reindexes by the fibre equivalences and interchanges the finite sums over classes and roots.
