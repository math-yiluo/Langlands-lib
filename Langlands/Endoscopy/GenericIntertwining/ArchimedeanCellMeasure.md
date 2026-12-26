# Product normalization of the refined Jacquet measure

This is the measure calculation for the archimedean product of Jacquet cells used in the induction-in-stages comparison of AGIKMS, Theorem 1.8.1 and §§2.1–2.3. It follows from the coordinates in `ArchimedeanCellChart` and left invariance of the two factor measures.

Let the group have its Borel measurable structure. Given `p : CellProduct a c d ψ χ` and `h : CellProduct.Opposites Q a c d`, `CellProduct.haar_chart` proves that pushing the product of the inner and outer Haar measures forward by `p.chart` gives a Haar measure on the domain of `d`. `p.normalizedCell h` retains all the geometry of `d` and uses this specific Haar measure. The resulting chart is measure preserving. The original Haar measure of `d` may have a different scale.

For the proof, write $e$ for the chart and $(r,s)$ for its inverse. Multiplicativity of $r$ and the right action of the outer subgroup in the second coordinate show that left translation by $z$ becomes

$$
(y,n) \longmapsto \big(r(z)y,\ s(z e(y,1)) n\big).
$$

Each fiber map is a left translation. `MeasurePreserving.skew_product` thus gives invariance of the product. The homeomorphism preserves finiteness on compact sets and positivity on nonempty open sets. For the s-finiteness used in the product argument, each cell on an opposite radical has closed domain by conjugation, hence a locally compact second countable domain.

`generic_normalized` and `smooth_normalized` transport genericity and the smooth Whittaker condition, which only use geometric and character data of the cell. Suppose the outer cell is generic, the inducing representation is unitary, and the inducing functional is smooth Whittaker for both the inner and the refined data. Given an entire inner family $L$ and an entire full family $\Omega$ **for the product normalization**, `jacquetStages_normalized` applies `jacquetStages_of_generic` to obtain `JacquetStages` at every inner exponent with inducing functional $(L x).\mathrm{val}$ and full family $\Omega$.
