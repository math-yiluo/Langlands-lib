# Proof of the comparison with translated tests

`germTranslation` proves `GermTranslationStatement`. The comparison is
used in the uniqueness argument of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1 (2016), V.6.2, pp. 565–566,
and in V.6.3–6.4, pp. 568–569. Haar coordinates stay fixed throughout.

For a smooth central displacement \(b(0)=1\), use
\(T_H f(x)=f(xb(H))\). Centrality gives the convention \(f(b(H)x)\).
Right translation preserves the auxiliary transformation law because
that law uses left multiplication. The support after translation by
\(z\) lies in the inverse image of the original support under
\(x\mapsto xz\). In the auxiliary case, a compact bound \(K\) downstairs
is replaced by \(Kp(z)^{-1}\). This proves translation stability for
both kinds of tests.

Consider the family of tests
\[
 U_H=\frac{T_H f-f}{\sqrt{\|H\|}}\quad(H\ne0),\qquad U_0=0.
\]
For every word in the differential operators of `ArchTest`,
`shift_word` shows that differentiating the shifted function gives the
shift of the differentiated function. Indeed, inversion turns right
translation into left translation, to which
`groupDirectionalValue_leftTranslation` applies.

Let \(g\) be any such derivative. Near \((0,x)\) write the smooth
function \((H,y)\mapsto g(yb(H))\) in a chart for \(y\). A local
Lipschitz estimate comparing \((H,y)\) and \((0,y)\) in this chart gives
\[
 |g(yb(H))-g(y)|\le C\|H\|.
\]
Thus the corresponding derivative of \(U_H\) is bounded locally by
\(C\sqrt{\|H\|}\) and is jointly continuous at \((0,x)\). Away from
zero, joint continuity follows by ordinary composition.

For \(H\) in the closed unit ball the projected supports have a common
compact bound, given by the image of the product of \(K\) and the ball
under \((y,H)\mapsto y p(b(H))^{-1}\). By `Space.stage_continuous`
the family is continuous in that fixed support space. Its inclusion
into the full test space is continuous. Consequently \(d(U_H)\) tends
to zero for each continuous linear form \(d\). Bounding its modulus by
one near zero and undoing the scaling yields weak decay with exponent
\(1/2\) on every adequate domain. At zero the difference itself
vanishes by \(b(0)=1\).

Finally, compose any distribution coefficient with the continuous
quotient map. For a pure tensor the evaluation difference is the
product of a logarithmic function and the scalar weak error just
estimated. Apply `logProduct` and use additivity for general tensors.
Hence for each lift the shifted and unshifted evaluations are weakly
equivalent. Symmetry and transitivity reduce the desired criterion to
`germDetermination` for the unshifted tests.
