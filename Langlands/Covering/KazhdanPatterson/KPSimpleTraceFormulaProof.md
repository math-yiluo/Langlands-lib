# The simple trace formula for the Kazhdan–Patterson cover

`Langlands.KazhdanPatterson.kpSimpleTraceFormula` proves `KPSimpleTraceFormulaStatement`. The source is Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS **64** (1986), §18, formula (18.1) and proof, pp. 81–82, and the Remark beginning on printed p. 83. The formulation uses the quotient by the lifted positive real scalars and the regular elliptic condition on the convolution at a single finite place, as explained in `KPSimpleTraceFormulaStatement`.

Write G for this quotient of the adelic covering group and Γ for the image of the rational splitting. For the convolution $f=f_1*f_2$, the result expresses the operator trace as

$$
\operatorname{tr}R(f)=\sum_j
  \operatorname{vol}((\Gamma\cap C_j)\backslash C_j)
  \int_{C_j\backslash G} f(x^{-1}\delta_j x)\,d\nu_{C_j}(x),
$$

where $C_j$ is the centralizer of the lifted representative $\delta_j$. Each term uses the compatible measures supplied for that centralizer and its two quotients.

## Proof

1. **The quotient and its measure.** The rational splitting projects to the principal matrices, and the coefficients are roots of unity of exponent dividing the degree of the cover. The results of `KPSplitCentreQuotientGeometry` and `KPSplitCentreRationalGeometry` give a second countable locally compact Hausdorff group G with discrete subgroup Γ. By `exists_kpSplitCentreQuotient_intertwiner`, the regular action on the supplied automorphic space is unitarily equivalent to the right regular action on $L^2(\Gamma\backslash G)$ for a measure compatible with Haar measure and counting measure. The scalar that compares the two quotient measures is absorbed in this unitary equivalence.
2. **Trace class.** `conjugate_integral` moves the unitary map through the vector integral. In `trace_convolution` this identifies the two integrated operators on the compatible quotient with conjugates of the given Hilbert–Schmidt operators. The convolution is continuous and compactly supported. By `integratedActionConvolution` its operator is the composition in the indicated order, hence trace class by `hilbertSchmidtProductTraceClass`. Conjugation back gives the required vector integral on the original space and preserves the trace.
3. **Contributing classes.** `kpSplitCentreRational_representatives` applies finiteness of rational classes to the compact image of the closed support in the adelic matrix group. It enumerates classes with a conjugate at which the convolution is nonzero. The local ellipticity assumption applies to these values. Invariance of characteristic polynomials under conjugation and descent from the completion show that every chosen rational representative is regular elliptic locally and globally.
4. **Support and unfolding.** By `kpSplitCentreRational_compact_closed` each chosen orbit is closed and each rational centralizer quotient is compact. Regularity of the compatible measures gives finite covolumes. Closedness gives integrability by `twistedOrbitFunction_integrable_of_isClosed`. The finite list and `exists_isCompact_twistedSupport` bound all contributing conjugators modulo Γ by one compact set. Thus the abstract kernel diagonal and unfolding result `abstractSimpleTwistedTraceFormula` applies. Its identity twist acts as the identity on the quotient and on functions, and the twisted orbital integrals reduce to ordinary orbital integrals.

This argument uses the two Hilbert–Schmidt hypotheses directly. The compact bound on contributing conjugators supplies the diagonal support hypothesis of the abstract trace formula, so the proof needs no separate spectral vanishing argument from cuspidality at the other finite place. The cuspidality assumption is retained in the statement.
