# Moving a regular chart inside its torus

A `LieTrace.RegularChart` records a maximal torus representing the full centralizer of a regular element, with a Lie coordinate on that torus. `RegularChart.move` keeps the torus and its inclusion, replacing the element by another regular element `x'` and the coordinate by a specified preimage of `x'` under the differential. This construction lets a change of Fourier data act on the coordinates of an ordinary diagram.

To check the centralizer condition, choose a maximal torus representing the centralizer at `x'` from regularity. Since `x'` comes from the original torus, `Lie.elementCentralizerTorusFactor` factors that inclusion through the chosen centralizer. Maximality makes the intervening map an isomorphism. `range_comp_isIso` checks on points that precomposition by an isomorphism preserves the range subfunctor. Thus the old inclusion represents the centralizer at the new point as well.
