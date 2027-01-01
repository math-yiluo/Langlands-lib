# Isolating elliptic constant terms

`EllipticProbes.Statement` gives a sufficient geometric criterion for
the tests in `EllipticPairing.Family.probes`. It implements a local
form of the variation of the first test in Mœglin–Waldspurger II,
X.3.5, p. 1166, between formulas (3) and (4). The same construction
applies to the second test at the distinguished Levi. The convention for
relative cuspidality is that of X.3.4, p. 1162, restricted to the
listed Levi family.

Let \(F\) be a nonarchimedean local field of characteristic zero. On
the ambient twisted group take two continuous conjugacy-invariant
parameters. The target \(Z\) of `Q` is Hausdorff and zero-dimensional.
The target \(T\) of `R` is zero-dimensional. These hypotheses are part
of the interpolation criterion even for abstract choices of labels.

`Q` defines the allowed space `Twisted.tests t Q.value`
with the exceptional labels of VIII.4.4, pp. 974–975. Identifying
this space with the geometric test space requires suitable semisimple
class coordinates. The topology of \(Z\) enters the passage from support
avoiding the exceptional labels to vanishing of the regular orbital
germs at those labels. `R` gives coordinates for cutting off rational
orbits. Its restriction to each piece through the embedded Levi points
must be a topological embedding. In particular the representatives in a
piece must be distinguishable in those ambient coordinates.

At a representative with nonzero orbital functional, `Charts.avoids`
requires its `R` label to lie outside the closure in \(T\) of three sets taken
together. These are the labels over exceptional `Q` values, the labels
of all other elliptic pieces and, for the distinguished piece, the labels
of all ambient regular points in the listed Levis that do not contain
a conjugate of the distinguished one. We assume coherent Levi orbital
measures, local constancy of the normalized constant term evaluations,
and locally finite measures positive on nonempty open sets in each
piece.

For each such representative there is an ambient test whose normalized
constant term has orbital value one there. Moreover, in any neighborhood
one can realize the indicator of a measurable subset of positive finite
measure with an allowed test. All other listed elliptic evaluations
vanish, and at the distinguished Levi the test is relatively cuspidal.
The normalization is `SourceLevi.eval`, so there is no extra Jacobian
between the Levi and ambient orbital values. The statement is conditional
on the coordinate and measure hypotheses and does not construct a global
system of representatives.
