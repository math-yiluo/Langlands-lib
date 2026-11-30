# Assembly of the Jacquet descent identity on Levi products

`exists_linearLeviJacquetTransfer` chooses a pointwise lift for each element of a complex basis of the fine Levi test space, then extends those choices linearly. For every admissible finite-length σ-pair the two trace functionals agree on the basis, which proves the equality on all tests. The Jacquet module is the actual unnormalized relative quotient.

For an irreducible twisted trace, `comp_mem_twistedSpectrum_span_of_leviJacquetTransfer` identifies its pullback along the chosen lift with the twisted trace of a finite-length relative Jacquet pair. The Library's `twistedDistribution_mem_of_finiteLength` gives membership in the span of irreducible twisted traces. Its constituents stay in the universe of the original carrier.

`twistedLeviJacquetDescentWithTransfer_of_prerequisites` applies the Mackey relations to the descent operators on the properly induced span. The generating pieces are indexed by proper block refinements and their depths are their numbers of blocks, bounded by the total rank. `InductionDescent.exists_identity_expansion` gives the identity as a finite linear combination of the descent operators. Applying this identity to any properly induced distribution and unfolding the operators gives the required formula. The same lift maps satisfy the actual trace equality and the span condition. `twistedLeviJacquetDescent_of_prerequisites` projects this result to the exact target type.

The two prerequisites here are the relative trace realization of Rogawski's Proposition 7.1 and the Mackey operator relations of his Lemma 8.2. The filtration argument gives the distribution-level form of Proposition 9.1, following Bernstein–Deligne–Kazhdan §5.5.

- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*, Trans. Amer. Math. Soc. 309 (1988), 215–229. Literature ID `rogawski-1988-twisted-trace-paley-wiener`, SHA-256 `86fbe930fc1db80a3a0f279db5d83af85b7e37dc7e041d813ebc9f5fdcb7c274`, Propositions 7.1 and 9.1 and Lemma 8.2, printed pp. 219–223.
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem for reductive p-adic groups*, J. Analyse Math. 47 (1986), 180–192. Literature ID `bernstein-deligne-kazhdan-1986-trace-paley-wiener`, SHA-256 `2f422d01982c19c65541cb15297694b573ec517220fe7ecd3c0ec180c8c1e472`, §5.5, printed p. 190.
