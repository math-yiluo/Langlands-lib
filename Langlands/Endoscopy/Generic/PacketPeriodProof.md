# Proof of generic existence from cutoff periods

`packetPeriod` proves [`PacketPeriodStatement`](PacketPeriod.md) by contradiction. If every member is nongeneric, it shows that each truncated period tends to zero along every ultrafilter refining the tail filter on the natural numbers. The finite packet sum would then tend to zero as well.

Fix such an ultrafilter and a member. Each smooth vector has its period eventually in the closed complex disk given by the derivative bound. `bounded_ultralimit` uses compactness to obtain a limit inside that disk. The same ultrafilter works for every vector because every tail belongs to it, even when the threshold in the bound depends on the vector.

`integrable_cutoffPeriod_integrand` uses continuity of the action, character, coefficient functional and cutoff, together with compact support of the cutoff, to give integrability for each Hilbert vector. The cutoff periods are therefore additive in the vector, and scalar multiplication also commutes with integration. Uniqueness of limits makes the limit function complex linear. Its bound by the same finite sum of derivative seminorms proves continuity.

The change of variables $x\mapsto xu$ for the right invariant Haar measure gives
$$
 A_a(c,R_a(u)v)=\chi(u) A_a(c(\,\cdot\,u^{-1}),v).
$$
By the translated cutoff estimate, the period with the shifted cutoff has the same limit as the original period. Thus the limit functional transforms by $\chi$. Nongenericity makes this functional zero. Summation along the fixed ultrafilter and `Filter.tendsto_iff_ultrafilter` now contradict the chosen packet sum.
