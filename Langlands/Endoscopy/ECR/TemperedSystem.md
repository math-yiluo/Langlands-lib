# Sign induction from weighted packet identities

`TemperedSystem.star` gives a conditional form of the equation in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Proposition 5.1.2](https://arxiv.org/abs/2410.13504v3). The calculation combines the first reduction in §5.2 with single derivatives from Appendix C.4. It uses the exchanged parameter and the original packet pairing. Its conclusion is

$$
 \langle s_{\widehat\phi},\pi\rangle_\phi = \beta(\phi)\beta(\pi).
$$

## Inputs

`TemperedSupport` specifies a family of occurrences, compatibility of its block presentations, the sign formula in terms of rank, and an infinitesimal multiset decomposition `SplitsAt` with a residual multiset assigned to each representation label. The intended rank is the split center dimension of a minimal Jacquet Levi on the identity component as in §4.4. A transition satisfies `Next` if it stays in the family and preserves the residual multiset. The two decompositions then have `CommonCore`.

`TemperedSystem` assumes the following data for the family.

* The paired part can be removed and a repeated good block can be removed twice, using the corresponding `LeviPacket` with its weighted induction identity. A nonzero coefficient of the selected ambient representation implies `Next` for the inducing occurrence.
* On the discrete locus `DerivativeTests` supplies the `PacketDerivative` identities for lowering any length greater than two and deleting any length two. `Closed` requires `Next` at each target position with a nonzero coefficient in the chosen derivative.
* `detect` requires that a discrete member of positive rank have a nonzero derivative among these tests. This is the input suggested by the argument for Corollary C.4.5 using cuspidal support, Casselman's criterion and exclusion of a conjugate-dual pair in a discrete parameter.

The packet identities carry the separation and parametrization assumptions of `LeviPacket` and `PacketDerivative`. Deducing these hypotheses, support compatibility and detection for the actual representations from Hypothesis 5.1.1 is outside this calculation.

## Argument

`DerivativeTests.reduced_iff` identifies simultaneous vanishing with the predecessor and initial sign conditions. A predecessor with opposite value prevents character descent, as does initial value $-1$ at length two. Conversely `derivative_or_reduced` supplies a nonzero test whenever the conditions fail. In the reduced case detection therefore forces rank zero.

`family` constructs a `DerivativeFamily`. For a pair removal, Fourier comparison in `LeviPacket.unique` produces the inducing occurrence. For a nonzero derivative the unique match gives a basis vector, so its coordinate is one and the closure hypothesis applies. Restricting or descending the packet character gives `Retains` in each case. Subtracting the two infinitesimal lengths with common residual length gives the required rank change. The sign equation follows by `DerivativeFamily.star`, which uses induction on the number of Weil constituents and the calculation on terminal chains.

`rank_zero_iff` also proves the reverse implication for the terminal case. Every pair removal or successful derivative has strictly positive cost, ruling out all four operations at rank zero. `rank_zero_iff_chains` uses the parity comparison to express the result as discreteness with alternating chains. `pos_iff` states the equivalent nonvanishing test for positive rank on the discrete locus. These are assertions about the supplied rank and tests, without an identification of rank zero with supercuspidality in all low ranks.
