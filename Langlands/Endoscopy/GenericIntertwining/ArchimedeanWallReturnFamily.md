# Regularization and the reverse parameter space

The same-Levi composition in [AGIKMS, Appendix A.6, p. 151](https://arxiv.org/abs/2410.13504v3) can be calculated with a single split dual, whereas the separate Weyl families are naturally indexed by the two split duals. This module checks compatibility of these descriptions for `Wall.Regularizes`.

`w.returningFamily σ` is an equivalence between families for the inverse lift on the split dual of $Q$ and families from $I_Q(w\sigma,w\nu)$ to $I_P(\sigma,\nu)$ indexed by $\nu$ on the split dual of $P$. It composes a change of index on dependent functions with the pointwise equivalence that identifies equal target data. Its value at $\nu$ is `w.returning` of the original value at $w\nu$.

`regularizes_identify_iff` follows by elimination of the equalities of the representation and parameter function. `regularizes_reindex_iff` transports agreement off the imaginary coordinates, continuity and norm identities by surjectivity. For the analytic scalar tests it composes with the continuous linear equivalence and with its inverse. These results give `regularizes_returning_iff` because evaluation of $w\nu$ on $w_{\rm split}^{-1}H$ gives $\nu(H)$.

Finally, `returning_smul` uses equality of the underlying sections. Thus `regularizes_returning_scaled_iff` applies to any scalar function of the evaluation coordinate, including a backward factor whose definition already accounts for reversal of the wall.
