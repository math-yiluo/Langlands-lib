# A compact cutoff on row frames

For a real or complex \(b\)-by-\(d\) matrix \(Y\), `rectangularRowGram` is \(YY^*\). The proposition `RowGramCutoffFor` gives a smooth nonnegative function \(\phi\) with compact support in the open set where \(YY^*\) is invertible. It takes the value \(1\) if \(YY^*=I_b\) and satisfies \(\phi(Yk)=\phi(Y)\) when \(kk^*=I_d\).

The proof composes the Gram map with a smooth bump supported in a ball about \(I_b\) contained in the invertible locus. For each entry, \(|Y_{ij}|^2\le (YY^*)_{ii}\) because the diagonal entry is the sum of the squared norms in that row. Thus a bound on the Gram matrix bounds the entries of \(Y\), and the closed support of the pullback is compact. Right multiplication by \(k\) preserves the Gram matrix.

The cutoff allows a function on full-rank row frames to be used in a compact matrix integral while preserving right invariance of the cutoff under the orthogonal or unitary group.
