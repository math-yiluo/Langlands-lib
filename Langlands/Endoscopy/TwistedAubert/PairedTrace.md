# The twisted distribution of a paired flag

AGIKMS §4.3, pp. 85–86, cancels geometric quotients exchanged by the twist. `PairedFlag.trace` gives this cancellation for a finite filtration with the individual comparisons in `PairedFlag`. Let \(\rho\) be an admissible representation of a totally disconnected locally compact group, and let \(T\) be the endomorphism on the filtered space. The group preserves the filtration and acts by \(\pi_i\) on its quotients. Assume also that \(T\rho(g)T\) preserves the filtration for every \(g\). This last property holds, for example, for an involution intertwining an automorphism of the group.

For each fixed index \(i\) of the permutation \(\sigma\), the map \(u_i\) on the quotient gives `fixedAction`. If the fixed quotient representations are admissible, the twisted distribution of \((\rho,T)\) is the sum of those of \((\pi_i,u_i)\) over these indices.

Use sections \(s_i\) and projections \(q_i\) from `PairedFlag.splitting`. When \(\sigma i<i\), the image of \(\rho(g)Ts_i\) lies in \(F_i\), where \(q_i\) vanishes. When \(i<\sigma i\), applying \(T\) to that image puts it in \(F_{i+1}\subseteq F_{\sigma i}\), so the second vanishing property applies. At a fixed index, compatibility gives
\[
 q_i\rho(g)Ts_i=\pi_i(g)u_i.
\]
These equalities pass through the algebraic integral by linearity. The finite-rank trace formula for a resolution of the identity then reduces the integrated trace to the fixed diagonal terms. The sections and projections need only be linear maps.
