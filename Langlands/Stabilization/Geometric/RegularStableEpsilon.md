# Stable epsilon values at coherent lifts

Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41, (3.10)–(3.12′), sums products with one distinguished place and treats the principal term on unstable tests. This module gives the regular evaluation criteria for these sums. It uses a measured system covering the strongly regular points, a regular normalization $N$ of the distribution basis, a Haar family satisfying `OnLifts` for $N$ and a set of places containing all infinite places.

`readLifts` evaluates a table at the projections of $\delta$ and multiplies by the inverse character of the common offset of the chosen lifts. The lemma `values_iff` identifies the resulting linear map with the stable evaluations multiplied by `basisScale` exactly when the prescribed values hold on all joint projections. This follows from `multiplier_eq` and surjectivity onto the joint tuples. For a product with a distinguished factor, `readLifts_single` separates the character at that place from the other factors. Each resulting evaluation is `stableEvaluation` at the corresponding local point of any one of the coherent representatives. The theorem `HaarFamily.stableEvaluation_apply` in `RegularStableSum` interprets this as a sum of orbital integrals with compatible measures.

Let $J_i$ be the local test restrictions, $b_i$ the ordinary maps and $d_v$ the distinguished maps for $v\in s$. Write $S_i$ for the local evaluation just described. For a linear map $E$ on the span of products $p(f)$ with $f_i\in J_i$, `auxiliary_iff` characterizes the auxiliary prescription by

$$
  \mathrm{basisScale}_N(\delta)\,\mathrm{stableRead}_N(E(p(f)))(\delta)
  = \sum_{v\in s} S_v(d_v(f_v))\prod_{i\ne v}S_i(b_i(f_i)).
$$

`principal_iff` assumes that the global stable map $q$ takes products to tensors of local stable images $\sigma_i(f_i)$ and that $b_i$ kills $\ker\sigma_i$. Its domain is the intersection of the product span with $\ker q$. On products with at least one unstable factor the sum runs only over $v\in s$ with $\sigma_v(f_v)=0$. Thus $d_v$ is used only on $J_v\cap\ker\sigma_v$. The proofs evaluate each summand and recover the linear identities by `ext_products` and `unstable_ext`, respectively. The latter uses the kernel formula for tensor products.

Existence of maps satisfying the prescriptions under local lift hypotheses is treated in `LeviProjectionEpsilon`. These criteria retain the common basis scale and do not establish comparisons at singular classes.
