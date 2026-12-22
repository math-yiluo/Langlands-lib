# Changing representatives in archimedean matching rows

The source side of the auxiliary matching equation of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3–8 must have the same transformation law as the target test. `row_translate` proves this over an `RCLike` field for the coefficients of `ArchIntegrals.matching`. The hypotheses include `FactorLaw`, `CompatibleMeasures`, and convergence for the orbital forms.

Let $\varepsilon$ be geometrically conjugate to $c\delta$ for an auxiliary central element $c$. `locus_translate` identifies the two source loci by testing the nonvanishing of the extended factor. As in the transversal argument of `SimultaneousTransfer.MatchingCovariance`, `Weighted.MatchingRepresentatives.sum_congr` reduces the equality of the finite sums to a comparison on rationally conjugate points. This includes the case of empty transversals.

`row_raw` writes each term using the full centralizer integral. `moving_conj` identifies the moving determinants by intertwining the adjoint maps via the differential of inner conjugation. `full_conj` applies `orbitalCharacter` to the transported measures on full centralizers. The change of the integral contributes $\omega(x)^{-1}$ and the factor law contributes $\lambda_1(c)^{-1}\omega(x)$, leaving only $\lambda_1(c)^{-1}$. Taking $c=1$ and identical target indices gives `row_independent` for two choices of source representatives.

`rowOnQuotient` descends each row to the invariant quotient using `Matching.kernel_le_ker_row`. Lifting an arbitrary class to a test gives `rowOnQuotient_translate`, the same covariance on the quotient, and `eval_transfer`, which identifies this functional with stable evaluation after any transfer satisfying the equations.
