# Restriction of a relative parameter to an embedding comparison

`EmbeddingSideStatement` evaluates a change of a relative Weil component on the image of one rational torus point. Assume a nonarchimedean local field of characteristic zero, a torus correspondence, and an `EmbeddingSide`. Each family of χ-data with compatible Weil form gives a second root product and an inverse comparison ratio. Suppose the old and new Weil components restrict to such inverse ratios, with second products $P,P'$. If the change lifts to a cocycle $\delta$ on the dual of a common quotient $Q$, and restriction is compatible with $f:U\to Q$, the inverse of the pullback of $\delta$ measures the change of the comparison ratios. The character of $\delta$ at $f(d)$ equals $\Delta_{II}(P')/\Delta_{II}(P)$.

At one match, `EmbeddingSide` collects the two signed root systems, orbit choices and paired change at $d\in U(F)$ as in `RatioPairingStatement`, with the two models and their maps to a common group over the Weil group. The torus inclusion in the comparison is injective. The root and model data are held fixed. `Realizes` requires a common family for the second product and the embedding ratio, with the latter inverse to the supplied cochain. This order comes from the representative $(A^{-1},s_U)$ of the dual class in the third term.

Write $j$ for the dual map of `RelativeQuotient` and $r$ for restriction to the larger comparison torus at this match. `Compatible` is the equality $rj=\iota\widehat f$, with $\widehat f$ defined by precomposition on cocharacters. The lift condition is $j\delta=b'/b$. These are hypotheses on the maps and representatives. Neither a realization of the full dual cycle nor the existence of a common quotient for all diagrams is asserted.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 39–40 for the inverse in the dual class and the comparison of embeddings and §4.6 pp. 48–49 for change (4.6.3).
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §4.3 p. 11 and §§5.2–5.4 pp. 13–14 for the pairing convention and the corrected dependence on χ-data.
