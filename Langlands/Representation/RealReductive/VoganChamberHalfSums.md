# Half-sums for the two orders of the roots

This is a calculation for the comparison of inductions in Vogan,
*Representations of Real Reductive Lie Groups* (1981), Definition 6.6.11
and Lemma 6.6.12 on pp. 418–419 and Theorem 6.6.15 on pp. 420–421.
It derives the restrictions of the chamber half-sums from the root
ordering in `VoganPolarizationGallery` and the change of Cartan in
`VoganImaginaryLift` and `VoganCuspidalRoots`. Throughout the comparison,
the split part of the real parabolic equals the ambient split Lie algebra
of the Cartan.

In the split-first order, the half-sum separates into the contribution
of positive split degree and that of positive imaginary roots. On split
vectors the second contribution is zero term by term. On compact vectors
the first vanishes by pairing each root with the negative of its
θ-transform. This involution preserves the positive split degrees. In
the compact-first order, the roots of positive compact degree contribute
zero on split vectors by the involution θ itself. The remaining roots,
`alignedPositive`, have positive split degree and zero compact degree.
These cancellations use `positiveRho_zero_of_involution`, which reindexes
the finite sum by an involution reversing the values of its summands.

For a cuspidal presentation the extension by zero on the split part takes
the local parabolic roots bijectively onto the selected imaginary roots.
The inverse restricts a weight along the complex Cartan inclusion.
Reindexing the local sum proves `imaginaryPositive_rho`. Extending the
compact cancellation by complex linearity and adding the original weight
gives `splitFirst_weight_inclusion` on the full local complex Cartan.
