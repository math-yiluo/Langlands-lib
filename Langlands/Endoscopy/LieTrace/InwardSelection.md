# The signed constant term for inward chamber displacements

`InwardSelectionStatement` is an internal interpolation lemma for the
sign in Waldspurger, *Une formule des traces locale pour les algèbres de
Lie p-adiques* (1995), V.1–2, p. 62. In the notation of `CutoffSelection`,
let \(r_j=j+1\) for \(0\le j\le d\) and let \(\lambda_j\) be `cutoffCoeff d j`,
the Lagrange coefficients at zero. The vertices before translation
come from \(H+r_jK\). Assume \(-H\) and each \(H+r_jK\) are positive
orthogonal sets. This allows the contribution of \(H\) to shrink the
truncation. No positivity of \(H\) at the extrapolation point is required.

Fix a measurable additive group \(T\) with s-finite invariant measure
\(\mu\) and a measurable set \(D\) of finite positive measure. Take
finite sets \(W\ne\varnothing\) and \(I\), and a selector
\(\kappa(j,w,t)\in I\) with measurable fibers in \(t\). There are complex
coefficients \(C_i\) with \(\sum_i|C_i|\le(\sum_j|\lambda_j|)^2\) which
work simultaneously for the following data.

* Take a Euclidean root set \(R\) and Levi space \(a\), with relative
  space \(V\) of dimension \(m\le d\) and volume \(\nu\), and families
  \(H,K\) as above.
* Let \(D,F\) be additive fundamental domains for countable subgroups
  \(\Lambda\subseteq T\) and \(\Gamma\subseteq V\) respectively, with
  \(0<\nu(F)<\infty\). For each \(w\) take a measurable surjective
  additive map \(p_w:T\to V\) carrying \(\Lambda\) into \(\Gamma\).
  Choose a permutation \(\sigma_P\) of \(W\) per chamber.
* Suppose for each \(j,w,t\) with \(t\in D\) there is a positive
  orthogonal set whose projected points are those of \(H+r_jK\)
  translated in each chamber \(P\) by \(-p_{\sigma_P(w)}(t)\). Suppose
  the points of \(\Gamma\) in their convex hull form a finite set \(A\)
  and the complex values \(b_i\) satisfy \(b_{\kappa(j,w,t)}=c\,\#A\)
  for a common complex number \(c\).

Then
\[
\sum_i C_i b_i=\frac{c}{\nu(F)}(-1)^m\,\mathrm{twistedWeight}(R,a,H).
\]
This assertion concerns the finite combinations of counts. Its application
to an orbital integral also requires the identification of the counts and
their measure factor.
