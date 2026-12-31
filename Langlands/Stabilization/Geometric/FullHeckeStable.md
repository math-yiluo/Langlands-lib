# Restriction of stable classes from full Hecke products

In the passage to the central height domain in Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41, the full unstable kernel must map into the stable kernel used on the domain. This module proves that implication for the sums in `FullHeckeProducts` under the regular normalization of the specified distribution basis and compatibility of the Haar family on its lifts.

Let $R$ be a tuple of finite measured local fibres whose points occur in the same global regular stable class $\delta$. Write $z_R$ for the tuple of shifts from the local reference points, $z_\delta$ for the offset of the normalized lifts and $a_\delta$ for their common ratio to the basis. For an unrestricted Hecke product sum $f$, `restrict_fibre_value` proves

$$
\zeta(z_R)\,S_R(f)=\zeta(z_\delta)\,a_\delta\,S^B_\delta(f|_{\mathrm{dom}}).
$$

Here $S_R$ sums the unweighted orbital integrals with the specified product quotient measures and $S^B_\delta$ sums the normalized ordinary basis values. First `heckeRows_fibres` identifies the tensor of projection rows with the left side. On pure products this follows from `projectionIntegral_eq`, the function-preserving inclusion of the compact tests and `projection_sum`. Linearity handles the span. `heckeRows_components` and `multiplier_eq` give the right side. For the local points of one coherent lift the two character factors agree and cancel, yielding `coherent_value`.

`restricted_kernel_iff` tests stable vanishing on the restriction by exactly the tuples described above. For the reverse implication each class admits coherent fibres by `fibre_of_occurs` and the regular image property. Since all the multipliers are units, the kernel clause of regular normalization applies. In particular `restrict_unstable` takes the full kernel into the restricted one. This defines `restrictStable` by the quotient universal property. `stable_basis_restrict` gives its evaluation by every stable basis distribution, with no regularity requirement on that distribution. The proof uses stability for this last descent and gives no expansion of a singular distribution into regular ones.
