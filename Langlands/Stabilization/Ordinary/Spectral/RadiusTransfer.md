# Discrete transfer over a radius fibre

This is a consequence of the infinitesimal transfer formula of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.5.7, p. 1216, with the radius convention in Arthur, *A stable trace formula I*, §3, (3.5), pp. 39–40. It works in the adelic realization, allowing general twists.

For a `DiscreteSource` write $d$ for `P.rows.dest`, the map on infinitesimal characters, and $r$ for the target `N.imaginarySize`. The contribution `transported` evaluated on a source test $g$ is

$$
\sum_{\xi\, :\,r(d(\xi))=t} \operatorname{tr}_{\xi}(P.\mathrm{stable},g).
$$

`sum_transported` shows that the contributions sum to the full source trace. `source_radius` identifies a contribution with `FixedRadius.trace` for the source norm if $r(d(\xi))=r'(\xi)$ at each label occurring with nonzero source coefficient. This compatibility is separate from the bounds for spectral transfer. At a label with no such constituent the inner trace is zero for either selection.

For a matching pair $f,g$ at a level containing the prescribed ramification, `on_match` equates the displayed sum to the target radius trace of the transferred coefficients on $f$. The hypotheses `P.Inputs N` include stable spectral induction on the source, transfer estimates, coherence and comparison on each source pair. `adelicTransferRealization` gives the sum over $d^{-1}(\nu)$ at each target label $\nu$. The auxiliary `regroup` first restricts the absolutely summable source traces by the indicator of $(r\circ d)^{-1}(t)$ and then sums over fibres of $d$. The indicator is constant on each fibre. Thus even different matching lifts at admissible levels give the same value.

`stable_transported` uses the pair stability considered in II, X.5.5(i), p. 1213, and X.5.8, pp. 1217–1218, as an explicit hypothesis at the source level. A decomposed null test has units outside that level. For each $\xi$ the sum over spherical characters vanishes term by term on this test, hence the trace at $\xi$ vanishes by `adelicUnitSum`. Summing over the prescribed fibre preserves this vanishing.
