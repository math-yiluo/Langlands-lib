# Distance under a shared apartment translation

`Langlands.Geometry.Metric.KP.dist_eq_of_lattice_translation` compares two
maps from a real tensor product of an integral lattice into a nonpositively
curved metric space. Suppose both maps have constant speed along each line
in an integral lattice direction. If translating both parameters by an
integral lattice element preserves their mutual distance, that distance
is constant on the entire tensor product.

The squared-distance midpoint inequality gives the estimate that the distance
between midpoints is at most half the sum of the two endpoint distances. The
proof first obtains the estimate for segments with one common endpoint by
applying the midpoint inequality twice. It then uses a third midpoint and the
triangle inequality for arbitrary endpoints.

Along a fixed lattice direction, the mutual distance is therefore
midpoint convex. Periodicity bounds it above by its value at zero plus the
sum of the two speeds, using the representative of the parameter in
$[0,1)$. Any increase over its value at zero would grow at least
geometrically on successive doublings of that parameter, contradicting
the bound. The midpoint inequality at opposite parameters now forces
equality. Tensor-product induction extends the resulting invariance from
real multiples of integral directions to all real translations.

This is a metric consequence of the midpoint inequality of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Definition 1.1.8. It supplies
the translation comparison used in the proof of Lemma 14.8.3.
