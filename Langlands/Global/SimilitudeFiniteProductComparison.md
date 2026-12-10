# Finite trace compatibility of similitude Haar products

The comparison theorems use two involutions on a nonzero finite-dimensional simple
rational algebra and a fixed full order. `finiteCongruenceLieVolumeRatio_eq_of_local`
assumes equality of the local cross products of the group and Lie lattice masses
at a fixed positive level. The two group measures are convergence-normalized
products with common convergence factors and residue. Both local additive families
have regular-trace Gram normalization, so the mass of each local lattice is the
square root of the local absolute value of the determinant of its Gram matrix.
Each finite adelic additive measure in a ratio denominator has the corresponding
normalization: the squared mass of every completed full Lie lattice times the
absolute value of its rational Gram determinant is one.

`measure_localOrderLieLattice_eq_localGramVolumeFactor` identifies the Gram
determinant by expressing the local order Lie lattice in the scalar extension
of a rational integral basis. The determinant is the image of a single rational
number under each completion map. For a simple algebra the determinant is
nonzero, so its local absolute values are one at almost all places. This gives
`eventually_measure_localOrderLieLattice_eq_one`.

The proof multiplies the group products by the opposite additive products using
`HasProd.mul`. Each additive product has finitely many factors different from
one, since its factors are square roots of local absolute values of a single
nonzero rational Gram determinant. Positivity and finiteness of the additive
masses permit division.

`AreLocalCongruenceVolumesCompatible` requires that the cross products for the
fixed order agree at every positive level on a single cofinite set of places.
At each place it requires a common positive volume factor that applies to both
groups for every full order, at depths that can depend on the order.
`AreLocalCongruenceVolumesCompatible.finiteTraceCompatible` also assumes
regular-trace normalization of both local additive families and common convergence
factors and residue for the group products. It constructs the corresponding finite
adelic additive measures, takes a common multiple of the depth thresholds at the
finitely many remaining places and applies the fixed-level comparison. It then
uses the equivalence between the ratio formulation and finite trace compatibility.
