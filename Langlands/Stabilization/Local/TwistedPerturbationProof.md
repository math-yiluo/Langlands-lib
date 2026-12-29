# From compact reduction to support of the singular limit

`twistedPerturbation` starts with the compact \(K\) supplied by `twistedReduction` for the closed support of the ambient test. Take a compact neighbourhood \(V\) of the identity in the Levi. Choose a compact \(\Omega\) whose interior contains the compact image of \(V\times K\) by \((z,y)\mapsto z^{-1}y\).

Suppose \(O\) misses the saturation of \(\Omega\) and \(p\) belongs to the closure of \(O\). A conjugate of a point of \(V^{-1}K\) cannot equal \(p\). Otherwise the preimage of the interior of \(\Omega\) under the inverse conjugation is an open neighbourhood of \(p\) meeting \(O\), a contradiction.

By continuity the multiplier \(z=\mathrm{cen}(t)\) lies in \(V\) near the identity. If the test is nonzero on an ambient conjugate of \(zp\), compact reduction writes \(zp\) as a Levi conjugate of some \(y\in K\). `ArthurData.conj_cen_mul` now writes \(p\) as the same conjugate of \(z^{-1}y\), which was excluded above. Evaluating the weighted orbit on quotient representatives shows that all the perturbed densities vanish. The resulting sum is eventually zero for every coefficient family. Restricting to the approach off the walls and using its nontriviality gives the asserted value of `arthurWeightedJ`.

For the geometric recursion, index the support theorem `CompactSystem.support` by pairs of distributions and carrying sets. For each uncorrected row and fixed test, the kernel of evaluation contains every generator in `PointExpansion` by uniqueness of limits. It contains their span, hence the distribution in the pair. The recursion propagates this bound to invariant test classes, with the same compact set for every pair at a given node and test.
