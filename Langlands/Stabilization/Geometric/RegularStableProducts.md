# The regular stable product on coherent lifts

Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41, (3.10)–(3.12′), passes from local orbital functions to a stable class on the central height domain. Here we calculate the normalization in the regular product formula. The hypotheses include a regular normalization $N$ of the distribution basis, a Haar family satisfying `OnLifts` for $N$, a measured system covering the strongly regular points and all infinite places in $V$.

For a regular stable class $\delta$, the points and measures in `N.lifts δ` represent its ordinary orbits. Write $a_\delta$ for `basisScale N δ`, the common unit relating their orbital integrals to the invariant basis evaluations, and $z_\delta$ for the common central offset of these lifts. Then `multiplier_eq` computes the multiplier of `LeviProjectionTable` as
\[
  \zeta_V(z_\delta)\,a_\delta.
\]
To see this choose one orbit in the nonempty stable class and use its tuple of projections. Transport the orbital ratio from its lift to the tuple of measured arguments. The quotient volume comparison for the reference product is one by the product Weil formula. Uniqueness of the ratio now identifies the resulting scalar with the one in `HaarFamily.factors` times the product of local weights. Cancelling those units gives the displayed formula.

For the Levi embedding and the distinguished places assume the central compatibility and splitting coordinate conditions of `stableSpan`. Let $f$ in the corresponding span of functions on the full product be given by a product of embedded local tests $g_i$. Choose any one orbit of $\delta$ and write $p_i$ for the local points of its specified lift. The theorem `stable_product_integrals` gives
\[
 a_\delta\,B.\mathrm{regularStableSum}_\delta(f|_{\mathrm{domain}})
 =\prod_{i\in V} S_{p_i}(g_i).
\]
Each $S_{p_i}$ sums actual orbital integrals for any finite choice of representatives of rational conjugacy in the regular geometric fibre and any compatible local measures. The restriction on the left is composition with `forgetHeight`. First `stable_product` applies `table_span` and the pure product identity for the projected rows. The inverse character factors in `stableEvaluation` multiply to $\zeta_V(z_\delta)^{-1}$, cancelling the character from the multiplier. Then `stableEvaluation_apply` identifies the individual factors with the stated sums. The unit $a_\delta$ remains explicit and no assertion about singular basis elements is needed.
