# The weight in the relative Levi pairing

For standard parabolics \(R \subseteq Q\), Lapid's partition and pairing in §5.1 (p. 317, (8)) and §5.2 (p. 320) use the cutoff \(\tau_R^Q(H_0-T)\). The weight in the corresponding adelic quotient integral is the product of this cutoff with the compactly supported weight on the coordinates of \(H_Q\).

`measurable_invariant_leviPairing_weight` proves that this product is measurable and invariant under \(R(F)\), \(U_R(\mathbb A)\), and \(M_R(\mathbb A)^1\). The Iwasawa heights for \(R\) and \(Q\) are invariant under these translations by the product formula for rational points, the vanishing of the logarithm on unipotent groups, and the definition of the norm-one group. Equality of \(H_R\) puts the change of \(H_0\) in the \(R\)-coroot span by `parabolicSpacesComparison`. The relative cutoff is invariant under addition from this span by `tau_add_of_mem_corootSpan`.

`integral_relative_partition` applies `truncationCancellation` to the first form. Its \(Q\)-constant term is the form itself by radical invariance. The weight on \(H_Q\) and the conjugate of the second form are invariant under \(Q(F)\), so they can be included in the summands of the resulting partition. Representatives of \(R(F)\backslash Q(F)\) are taken from the relative coset quotient, and right translation permutes the cosets. With absolute integrability of each mixed term on \(R(F)\backslash G(\mathbb A)\), `unfold_discreteQuotientMeasure` identifies its integral with the corresponding term of the partition on \(Q(F)\backslash G(\mathbb A)\). This is the unfolding used in Lapid §5.2, p. 320.

`integrable_integral_relative_pairing_iff_levi` applies Iwasawa integration at \(Q\) to each term on \(R(F)\backslash G(\mathbb A)\). The kernel descends by rational \(R\)-invariance and is invariant under \(U_Q(\mathbb A)\), which lies inside \(U_R(\mathbb A)\). Iwasawa integration gives the product of compact Haar probability and the Levi quotient measure for \((R\cap M_Q)(F)\backslash M_Q(\mathbb A)\). In these coordinates \(H_Q(mk)=\log_Q(m)\) and the cutoff is independent of \(k\). The inverse modulus of \(Q\) is the character power with exponent \(-(\rho_Q+\bar\rho_Q)\), since \(\rho_Q\) is real and \(2\rho_Q\) is the modulus parameter. The resulting pointwise identity gives both the integrability equivalence and the equality of the integrals. The Iwasawa computation uses the measure convention of Lapid §5.1, pp. 318–319, in the pairing of §5.2, p. 320.

`integrable_and_inducedInnerProduct_eq_quotient` applies Iwasawa integration at \(Q\) to the untruncated product. The weight depends on \(H_Q\), so the kernel descends under \(Q(F)\) and is invariant under \(U_Q(\mathbb A)\). In Iwasawa coordinates the kernel times the inverse modulus is `inducedInnerProductIntegrand`. The integrability of that integrand gives absolute integrability on the full rational quotient and allows Fubini to identify its integral with `inducedInnerProduct`.

`leviTwistedTruncatedInnerProduct_eq_inducedInnerProduct` combines these comparisons for an
Iwasawa-compatible Haar measure. Its premises supply absolute integrability of each mixed
term, absolute convergence of the Levi integral at zero, and equality of the fibre pairings.
After unfolding the partition it uses the unipotent average and fibre projection in
`integral_weight_mul_relativeTruncation_conj_eq`. The Iwasawa comparison and Fubini express the
resulting terms in the coordinates of the weighted Levi integral.
