# Simultaneous local and global normalization of reference functions

The reference functions for factoring a central integral must have integral one locally and have a product with nonzero integral globally. `kpTraceCentreNormalization` constructs such functions from compatible proper projections.

Let $A_i$ be locally compact Hausdorff groups with Borel measurable structures and let $Z$ be a Hausdorff space with a distinguished point $1$ and a Borel measure positive on open nonempty sets and finite on compact sets. Suppose there are proper maps $a_i:A_i\to R_i$ and $p:Z\to\prod'_i(R_i,U_i)$ with $p(1)_i=a_i(1)$. Here the $R_i$ are locally compact Hausdorff spaces, and all but finitely many $U_i$ are compact and open.

The theorem supplies Haar measures $m_i$, continuous compactly supported complex functions $b_i$ on $A_i$ of integral one, and a continuous compactly supported complex function $B$ of nonzero integral on $Z$. Whenever $p(z)_i=a_i(y_i)$ for all $i$, we have
$$B(z)=\prod_i b_i(y_i).$$
For almost all indices $b_i$ is the indicator of the preimage of $U_i$.

To prove this, choose a nonnegative reference function on each $R_i$, nonzero at $p(1)_i$. Use the indicator of $U_i$ whenever it is compact open and contains that point. On the finite exceptional set use `exists_continuous_one_zero_of_isCompact` at the singleton. Apply `kpTraceRestrictedTest.reference` to the product pulled back along $p$. For each local pullback by $a_i$, properness gives compact support and positivity at the identity gives positive integral. `kpTraceNormalizedHaar` scales a Haar measure by the reciprocal of this integral, and `kpTraceNormalizedHaar_spec` proves the normalization for the complex inclusion of the real function under these hypotheses.
