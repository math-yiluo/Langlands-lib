# Conjugation on the graph

`CriticalTrace.swapsOfSquare` gives a criterion for the action in
`CriticalTrace.Swaps`. Suppose the ambient twist sends \((x,y)\) to
\((\theta y,\theta x)\), and \(D.s^2\) centralizes the ambient dual.
Write \(D.s\) as the product of the element with coordinates \((p,q)\)
and the ambient twist, using `EndoscopicDatum.s_mem`. The action is
\((x,y)\mapsto (r(y),s(x))\) with \(r=\operatorname{Ad}(p)\theta\)
and \(s=\operatorname{Ad}(q)\theta\). Applying it twice to \((1,y)\)
gives \(s(r(y))=y\). Therefore \(r=s^{-1}\).

Write \(f\) for the composite of the product coordinates and the
inclusion of the ambient dual in the matrix group. In `criticalSwap` the
map \(d(x)=f(x,\theta x)\) is continuous because it equals
\[
 f(x,1)\,D.s\, f(x,1)\, D.s^{-1}.
\]
This argument uses only continuity of the product coordinates.
`Coefficient.connectedSpace_GL` gives connectedness of the range.
It contains the identity and centralizes \(D.s\), so
`EndoscopicDatum.mem_dual_iff` puts it in the endoscopic dual.
Conversely, commutation with \(D.s\) forces the second coordinate to
be \(\theta\) of the first.

Let \(z\) be central in the endoscopic dual. To check commutation with
\(f(p_1,p_2)\), take the first coordinate of the commutation with
\(d(p_1)\) and the second of the commutation with \(d(\theta^{-1}p_2)\).
This proves the centre inclusion.

If \(f(p_1,p_2)\) is a datum automorphism, its conjugation and that by
\(d(p_1)\) both preserve the endoscopic dual. Their values agree in
the first coordinate and hence on the whole graph. The automorphism
therefore lies in `outKernel`. Applying the quotient equality criterion
to the difference of two representatives proves the claim about `Out`.
