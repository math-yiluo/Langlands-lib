# Recursion across Levi spaces

In Mœglin–Waldspurger II.1.6, a fixed source Levi and a fixed choice of
measures give one distribution space $V$ for all the ambient Levi spaces
above the source. For each index $i$ the `LeviChart` records the height map
and the orbital quotient. `WeightedRow` requires finite dependence on the
height components of almost compact classes, and on compact representatives
it imposes

$$I_i(\gamma,f)=J_i(\gamma,f)-\sum_l I_l(\gamma,\phi_{li}(f)).$$

The hypotheses in `WeightedConjugation` present the conjugation argument
for this recursion. Only $l<i$ contributes. The normalized differences
$\delta_{iy}$ generate a subspace containing the orbital kernel. Their
images under $J_i$ are sums of $J_k$ on the proper terms $q_{iyk}$. Under
$\phi_{li}$ the corresponding sum has an extra diagonal term given by
$q_{iyl}$ viewed as an almost compact orbital class. These are the identities
needed to cancel the two changes under conjugation. All analytic maps and
their identities are inputs.

`WeightedHeights` uses the projected multiplier condition
`LeviChart.AlmostHeight` for $\phi_{li}$ and a multiplier condition for
$J_i$ on a spanning set. In the intended application the generators are
individual orbital distributions with measures, $h_i$ is their height and
$p_{li}$ projects Levi heights, allowing for the choice of origins. The
values assigned by $h_i$ off the spanning set play no role. The projections
are used only on strict inclusions. This formulation isolates the induction
behind II.1.7(1) without asserting any orbital support of $I_i$.
