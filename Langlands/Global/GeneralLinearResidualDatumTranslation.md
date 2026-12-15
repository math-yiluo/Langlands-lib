# Translating the test profile in a packet pairing

For a block datum $d$, section $\varphi$, vector $y$ in the canonical $L^2$ space and profile $h$, `datumTranslatePairing` is the function
\[
 x\longmapsto \langle y|_{G^1}, P_\varphi(h(\cdot-x))\rangle.
\]
Here the first entry denotes the canonical norm-one pullback and the second is the packet evaluated on quotient representatives. The definition uses the integral `datumProfilePairing` from `GeneralLinearResidualHigherPacketPairing`. The translation variable ranges over the full real coordinate space of the blocks. At zero this recovers the original pairing.

`continuous_datumTranslatePairing` proves continuity for a smooth compactly supported profile and a cuspidal datum section whose block realizations are trivial on the split centres. This is a consequence of two estimates for cuspidal data.

* By `finite_cosets_cuspidalDatumCentreProjection`, only finitely many summands can contribute to a compactly supported packet at a given representative. We can therefore subtract packets term by term.
* Near a given translation $x$, take a smooth compactly supported cutoff $B$ equal to one on the sum of the closed unit ball about $x$ and the closed support of $h$. Uniform continuity of $h$ gives, for $z$ sufficiently close to $x$, a pointwise packet difference bounded in absolute value by $\varepsilon$ times the absolute packet for $B$. Indeed, both translated profiles vanish outside that sum of compact sets.

The square of this absolute packet has finite lower integral by `lintegral_cuspidalDatumAbsolutePacket_sq_lt_top`. Monotonicity of the lower integral gives the corresponding $L^2$ distance bound directly. The packet classes exist by `memLp_datumPacketOnQuotient`. Continuity of the inner product with the fixed pullback now gives the result.
