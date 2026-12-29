# Subtracting the compact links at a common regular point

`Twisted.twistedLinks` proves `TwistedLinksStatement` under its five
stated laws. Fix a common regular point $p$ and let $\gamma$ be its
normalized Levi evaluation `M.tests.eval p.val`. For an ambient compact
class $f$, the correction to the compact defect is the Levi evaluation of
**ordinary minus endoscopic** theta.

## The two expansions

`LinkData.pair` makes a `LinkPair` with common regular points as indices.
For the ordinary link, `CompactSystem.LinkStatement` uses the compact
recursion, the theta recursions and the invariant expansion of $J$.
At the top, every index satisfies $l\leq\top$, so the sum runs over the
whole interval.

For the endoscopic link, `SourceStabilityLaws` puts $\gamma$ in
`regularGeom L` and hence in `sourceGeom M`. The image equality `C.E.image`
puts it in the range of the sum of the Levi transfers. Surjectivity of
`S.top` writes the top class as `S.top f`. The transfer clause of
`EndoscopicLinkStatement` now applies with `S.computes` and the principal
or transferred expansion `S.single f` for each stable input.

## Sign and transport

The first conclusion of `LinkPair.WeightedDifferenceStatement` subtracts
these expansions. In the endoscopic compact row minus the ordinary one,
the change of weighted form contributes only at the top by `proper`. The
change of theta contributes only at the bottom by `above`. Solving for the
top defect moves this second contribution across the equality, giving

$$
 I^{\mathcal E}(\gamma,f)-I(\gamma,f)
 = {}^c I^{\mathcal E}(\gamma,f)-{}^c I(\gamma,f)
   + I^{\widetilde M}\bigl(\gamma,
     (\mathrm{ordinaryTheta}-\mathrm{endoscopicTheta})(f)\bigr).
$$

Here `atTopE` and `atTop` identify the left side with `regularRow C f p`.
Linearity of `S.bottom` carries the transported difference to the
difference in the bottom chart, where `atBottom` gives the displayed
Levi evaluation. This argument needs no support bound.
