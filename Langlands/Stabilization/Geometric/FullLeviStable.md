# Stable restriction for almost compact Levi products

Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41, forms sums of products with a distinguished local factor and then restricts to central height. This module compares the stable values before and after restriction on the span used for those sums. The exceptional factor can be almost compact with the support conditions of `LeviPlaceTests.special`. The remaining factors are ordinary. The hypotheses on the selected places and the centre are those of `stableSpan`.

The local tests come from `measuredPlaces`, with unitary central character and chosen measure frames. `leviValues` applies `rowValues` to the finite sums in `fibreRows`. The arguments run through every tuple of finite presentations of regular stable fibres with measures compatible with the given Haar family. `leviRead` embeds the quotient by the kernel of this map into functions on those tuples. Its injectivity follows by lifting a class to a representative and testing membership in the kernel.

Fix a regular normalization of the distribution basis and assume Haar compatibility on its lifts. If every local point of a tuple $R$ occurs in a global class $\delta$, `levi_weighted` gives

$$
 \zeta_V(z_R)\,\mathrm{leviValues}(f)(R)
 = \zeta_V(z_\delta)\,a_\delta\,S_\delta(f|_{\mathrm{dom}}).
$$

Here $z_R$ is the tuple of local offsets, $z_\delta$ the common offset of the chosen lifts, $a_\delta$ the basis scale, and $S_\delta$ the regular stable sum in that basis. The proof uses `table_span` and `multiplier_eq` for the right side. On a product the projection value at each place equals the finite geometric sum times its character factor by `projection_sum`. Induction extends the equality to the span. At coherent lifts the two offsets agree and cancel.

`levi_kernel_iff` characterizes the kernel of restriction to the stable quotient by vanishing on all such jointly occurring tuples. The reverse implication chooses an ordinary orbit in each stable class, presents its local fibres using `fibre_of_occurs`, and uses injectivity of the scaled regular readings. This yields `restrictLevi` on the full quotient. `restrictLevi_read` computes its scaled stable sums and `restrictLevi_eval` gives evaluation by any stable basis functional on the restricted representative. Identifying singular basis functionals with specific products of local distributions requires further comparison.
