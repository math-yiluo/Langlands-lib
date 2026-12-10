# The top circle weight in an exterior power

For a finite circle-weight basis, let \(p\) count the positive basis weights and
let \(z\) count the zero weights. The weight equal to the sum of all positive
basis weights occurs on the exterior basis vectors indexed by subsets that
contain all positive indices and contain no negative indices. Its dimension
in degree \(q\) is zero for \(q<p\) and \(\binom{z}{q-p}\) for \(q\geq p\).

This is the exterior-basis calculation behind
`ExteriorPowerCircleWeights`, allowing zero basis weights. In the complex
general linear example these are the diagonal directions of the complexified
tangent representation. The resulting exterior factors agree with those
in Clozel, *Représentations galoisiennes associées aux représentations
automorphes autoduales de GL(n)*, 1991, §3.2, printed pp. 112–113.
