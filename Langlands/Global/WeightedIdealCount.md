# Weighted counts in products of number fields

For a number field \(K\) of degree \(d_K\), write \(B_K(r)\) for the closed
ball about one of radius \(r\) in its mixed space. This is a product of real
intervals and complex discs, using the ordinary modulus at complex places.
Volume means Lebesgue measure in the real coordinates and ordinary plane
area in the complex coordinates. Define

\[
 C_K(I,r,x) = x^{-d_K}\#(x B_K(r)\cap I),\qquad
 D_K(r) = \frac{\operatorname{vol} B_K(r)}
 {2^{-r_2(K)}\sqrt{|\operatorname{disc} K|}}.
\]

Here \(I\) is a nonzero fractional ideal embedded in mixed space, \(r_2(K)\)
is the number of complex places, and we consider positive dilations \(x\).
These quantities are `count` and `density`. The finite mass `mass` is the
reciprocal absolute norm of the ideal.

`WeightedIdealCountStatement` fixes a finite family of fields \(K_i\),
radii \(0<r_i<1\), and real dilations \(x_{ni}\) tending to positive
infinity for each \(i\). Take an arbitrary indexed family of tuples of
ideals \(I_{ai}\) and real coefficients \(c_a\). If the family
\(c_a\prod_i N(I_{ai})^{-1}\) is summable, the asserted limit is

\[
 \lim_{n\to\infty}\sum_a c_a\prod_i C_{K_i}(I_{ai},r_i,x_{ni})
 =\left(\prod_i D_{K_i}(r_i)\right)\sum_a c_a\prod_i N(I_{ai})^{-1}.
\]

## Mathematical origin

This internal statement packages a lattice estimate for weights expanded as
linear combinations of ideal indicators. The fixed ideal main term comes
from lattice point counting (`ZLattice.covolume.tendsto_card_div_pow'` for
integer scales in Euclidean space) and `NumberField.mixedEmbedding.covolume_idealLattice`.
The latter gives the covolume as the denominator of \(D_K\) times \(N(I)\).
The radius restriction keeps the origin out of every positive dilate. This
makes an estimate uniform in the ideal plausible even for very large norms,
since any nonzero element of \(I\) has absolute field norm at least \(N(I)\).
Such an estimate allows the use of `tendsto_tsum_of_dominated_convergence`
for signed weights. The statement includes real dilations so that different
fields can be scaled by different powers of a positive real parameter.
