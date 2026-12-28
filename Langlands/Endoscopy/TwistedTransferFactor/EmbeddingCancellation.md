# Cancellation for changes of embedding ratios on a common quotient

`EmbeddingCancellationStatement` concerns two systems of relative terms on a set of matches over a nonarchimedean local field of characteristic zero. Assume a torus correspondence, an `EmbeddingSide` at every match, and an `EmbeddingChange` at every ordered pair. Write $m(x)$ for the new second factor at $x$ divided by the old one. The third factor at $(x,y)$ changes by $m(x)/m(y)$. Both corrected relative products, with or without the same discriminant, and the predicates defining their absolute solutions are unchanged. With any unchanged prefactor, the uncorrected product changes by $(m(x)/m(y))^2$. Thus it is unchanged precisely when this square is one at every ordered pair.

The construction `EmbeddingChange.updated` preserves the splitting terms and the geometric cycles. It uses the new root products and replaces the dual cycles in the given pairings. Each `EmbeddingChange` supplies a common torus $Q$ with the maps and classical pairing law of `RelativeQuotient`. The geometric cycle projects to the image of the first rational point divided by the image of the second. The dual inclusion is a topological embedding. The dual representatives have continuous Weil components, equal second coordinates and pointwise quotient in the image of that inclusion. Their restrictions on each side must be the inverse embedding ratios for the χ-data giving the corresponding root products. Restriction on the dual of $Q$ must agree with the dual of the map to $Q$ followed by the small torus inclusion.

These hypotheses allow for the central quotient in the relative geometric construction. They require maps from the individual tori to $Q$. The argument needs no projections from the geometric quotient to those individual tori. The statement assumes the comparison data and does not construct them for arbitrary diagrams or exhibit a case where the square differs from one.

The sign comes from evaluating the change in the Weil coordinate of $(A^{-1},s_U)$ using the classical normalization on tori. The old product has the same sign on II and III, whereas the two corrected products give these terms opposite signs.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 37–40 for the relative cycles and the comparison of embeddings, §4.6 pp. 48–49 for change (4.6.3), Appendix A.3 (A.3.13) p. 137 for reduction to tori.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §4.3 p. 11 for the classical torus evaluation, §§5.2–5.4 pp. 13–14 for the sign correction and χ-independence.
