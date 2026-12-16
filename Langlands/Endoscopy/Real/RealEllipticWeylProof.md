# Fixed Weyl representatives in signed elliptic charts

`Langlands.Endoscopy.Real.realEllipticWeyl` proves `RealEllipticWeylStatement`.
In a complex chart \(E\), write \(R(a)\) for the rotation with multipliers
\(a_i,a_i^{-1}\) on pair \(i\), and \(M\) for the exchange of the last pair.
The indices are `some i` for the first \(m\) pairs and `none` for the last.
Let \(N_w=E.\mathrm{lift}(w)\) for a signed order \(w\). The proof shows that
\(N_w\) has determinant one and that every special normalizer with fixed class
is \(N_wR(b)\) for a unique \(w\) and some \(b\).

This gives the fixed representatives used in the matrix model of the statement.
The motivation is the choice of a fixed lift immediately before (6.9.5) in
Kaletha–Mezo, arXiv:2605.06922v1, §6.9, p. 72, in the even orthogonal setting
of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1,
pp. 195–197. The argument below uses only the chart and torus calculations.
The character relation itself is outside its scope.

## Determinant of the lift

On every pair replace \((x_i,y_i)\) by \((x_i+y_i,x_i-y_i)\). An exchange
negates the difference and fixes the sum. In `det_reorder`, permuting the rows
of the matrix in these coordinates by two copies of `w.index` gives a diagonal
matrix. The row permutation has sign \(\operatorname{sgn}(w.\mathrm{index})^2=1\).
The sums contribute ones, and each difference contributes \(-1\) for an exchange
and \(1\) otherwise. If there are \(k\) exchanges among the first pairs, their
product is \((-1)^k\). The last contribution is also \((-1)^k\) by the definition
of `w.flip none`. Thus `flip_product` gives total product one. Conjugation by
the chart preserves the determinant, proving `ComplexChart.lift_special`.

## Recovering the signed order

For a normalizer \(n\), conjugation by \(n^{-1}\) defines an injective map
\(\varphi\) on torus points with
\[
  nR(\varphi(a))=R(a)n.
\]
The fixed class equation is \(Mn=nR(b)M\) for some \(b\). Both \(M\) and
\(R(b)M\) act on rotations by \(\theta\), which inverts only the last
multiplier. Moving a rotation across this equation gives
\(\varphi(\theta a)=\theta\varphi(a)\) in `fixed_pullback`.

Take the vector \(x\) whose chart coordinates are \((1,0)\) on pair \(i\)
and zero elsewhere. Then \(nx\) is nonzero and \(R(a)nx=\varphi(a)_i\,nx\)
for every \(a\). Choose one nonzero component of \(nx\) in the chart, say on
pair \(p(i)\). Cancelling that component in the eigenvector equation gives
\[
  \varphi(a)_i = a_{p(i)}^{\,(-1)^{c(i)}}
\]
where the bit \(c(i)\) records whether the component is the second one.
The choice works simultaneously for all \(a\).

In `pullback_order`, a missing index in the image of \(p\) would make the
point with multiplier \(2\) there and \(1\) elsewhere have the same image
under \(\varphi\) as the identity. Thus \(p\) is surjective, hence bijective
by finiteness. If \(p\) sent the last pair to a first pair, commutation with
\(\theta\) on the constant tuple \(2\) would force \(2=2^{-1}\). Removing the
fixed last index gives the permutation of the first pairs. Together with their
bits this defines \(w\). According to the last bit, \(\varphi\) is either the
pullback \(w^*\) or \(w^*\circ\theta\).

## Removing the remaining rotation

By `lift_rotate` and `mirror_rotate`, the two possible pullbacks are realized
by \(g=N_w\) and \(g=MN_w\), respectively. If \(n\) and \(g\) induce the same
pullback, \(ng^{-1}\) commutes with every rotation. Applying `realEllipticStable`
with the same chart twice shows that \(ng^{-1}=R(a)\), since the transition
from \(E\) to itself is the identity. Hence \(n=R(a)g=gR(\varphi(a))\).
The determinant of every rotation is one and `det_mirror` gives \(\det M=-1\).
Specialness of \(n\) therefore excludes \(MN_w\).

Finally, a right rotation does not affect the pullback. Equal factorizations
thus give equal pullbacks by injectivity of `E.rotate`. `SignedOrder.pull_injective`
recovers the permutation by testing one coordinate at a time with multiplier
\(2\), then recovers the bits by testing the constant tuple \(2\). The argument
also covers \(m=0\), when only the last pair is present.
