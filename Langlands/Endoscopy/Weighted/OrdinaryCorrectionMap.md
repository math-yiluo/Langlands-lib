# Transport of corrected Weyl representatives

Let \(p\) and \(q\) be split pinnings over fields \(K\) and \(k\), with
an isomorphism \(\phi:K\to k\). Fix Kostant root maps \(r\) at \(q\).
`CorrectionMap p r φ` records a homomorphism from rational points of
the first group to affine \(k\)-points of the second. A bijection \(e\)
on roots preserves simple roots, positivity and reflection permutations.
The homomorphism must carry each simple Tits representative to the
corresponding `r.simpleLift`, and each coroot evaluated at \(t\) to
the corresponding coroot evaluated at \(\phi(t)\).

Suppose that the coefficients \(A_i\) in the transfer factor satisfy
\(\phi(A_i)=z.\mathrm{value}(e(i))\) for a regular Cartan point \(z\).
For each target Weyl element \(v\), `CorrectionMap.corrected` gives a
source Weyl element \(w\) and a reduced word \(\ell\) for \(v\). The
root actions correspond under \(e\), and the homomorphism takes
`Splitting.corrected p n A w` to `r.correction z v ℓ` for every
canonical Tits section \(n\).

The proof compares the defining formulas in `TransferFactor.SplittingProduct`
and `Weighted.KostantCorrection`. First, induction compares the root
permutations of corresponding words. Two Weyl elements with the same
permutation coincide because their quotient preserves the base, by
`weyl_eq_one_of_mem_based`. Thus a shorter expression for the lifted
word would yield a shorter expression in the target. Second, the
inversion sets correspond since they select the positive roots sent
negative by the inverse permutation. Reindexing the finite torus product
and using the coroot condition identifies the torus terms. Finally the
canonical section is a product along the lifted reduced word, so applying
the simple lift condition to each letter gives the remaining factor in
the prescribed order.
