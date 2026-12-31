# A twisted regular slice with small conjugators

`RegularSlice.near_with_conjugator` concerns a connected reductive group over a characteristic-zero nonarchimedean local field. The twist has finite geometric outer order. For a strongly regular point \(p\), take any neighborhoods \(U\) of \(p\) and \(V\) of the identity. Every sufficiently nearby \(y\) is \(g^{-1}q\theta(g)\) with \(g\in V\), \(q\in U\) and \(qp^{-1}\) in the twisted stabilizer of \(p\).

The proof adapts the chart and tangent calculation in `Langlands.Endoscopy.SimultaneousTransfer.RegularSlice`. Write \(\sigma=\operatorname{Int}(p)\theta\) and let \(i\) be the inclusion of the represented fixed subgroup. The chart is
\[
   (g,z)\longmapsto g^{-1} i(z)\sigma(g).
\]
For \(a=d\sigma\), `TwistedSemisimple.ker_displacement` gives \(\ker(1-a)^2=\ker(1-a)\) under the outer order hypothesis. The linear splitting in `RegularSlice` now writes any tangent vector as \(-x+w+ax\), with \(w\) fixed by \(a\). The subgroup representation identifies the fixed vectors with the image of the tangent map of \(i\). Lifting the two vectors to dual numbers proves surjectivity of the chart differential at the identity pair.

Continuity of inverse twisted conjugation gives neighborhoods \(D\) of one and \(W\) of \(p\) such that moving a point of \(W\) back by any \(g\in D\) lands in \(U\). The smooth image lemma `near_image` is applied with the **first** projection constrained to \(V\cap D\). Applied to \(yp^{-1}\) near one, this gives the desired conjugator and \(q=i(z)p\). Restricting \(y\) to \(W\) then gives \(q\in U\).
