# Changing regular quotient measures to the product convention

The product formulas in Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41, (3.12)–(3.12′), involve a common normalization across each regular stable class. This module compares the product Haar convention with a given regular orbital normalization of the distribution basis. The basis and the stably null space are fixed throughout.

`HaarFamily.MatchesBasis` asks, for each regular class, for one collection of coherent lifts normalized by that Haar family whose sum vanishes on the kernel of the basis sum **at that class**. The theorem `matchesBasis_iff` proves that, given an initial regular normalization, this criterion is equivalent to the existence of a regular normalization satisfying `OnLifts`. The forward direction keeps every original representative. The criterion itself still requires verification for a specified family and basis.

The proof proceeds as follows.

1. `OrbitalRatio.rescale_exact` uses uniqueness of the invariant quotient measure up to scale. Rescaling preserves integrability, and multiplies the ratio to the basis by the positive scale viewed as a complex unit.
2. `kernel_iff_scale` applies `regularKernelAt_iff` to measures on the original points. Since the initial ratios coincide, the kernel condition holds precisely when the new measures differ from the old ones by one factor for the whole class. Uniqueness of the individual ratios gives the necessary direction.
3. `remeasure_ratio` checks the full translated `CommonRatio` condition. Any system of central multipliers allowed there still uses the original centralizer quotients. The common factor thus pulls out of every translated integral, including when translation changes the stable class.
4. `MatchesBasis.at_original` transports the witness measures back to the original representatives. The kernel criterion transfers by the common character correction. `MatchesBasis.normalization` then uses the preceding steps to obtain the translated ratios and integrability. The nonzero common factors cancel in the vanishing conditions for the regular sums, so the same stably null space works. Conversely, a compatible regular normalization supplies the witnesses by its orbital ratios.
