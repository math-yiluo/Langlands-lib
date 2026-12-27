# Passing a closed fibre weight to a partial trace

`PartialTraceStatement` is an operator lemma for the comparison with
weighted Levi terms in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. I, V.1.2, p. 471. It uses the closed
graph of the weight and the ordinary kernel, extending the trace
conclusion of `WeightedKernelStatement` to the case where the weighted
kernel may lack a continuous representative.

Let \(X\) be a compact second countable space with Borel probability
measure \(\mu\), \(E\) a separable complex Hilbert space and \(H\) a complex
Hilbert space. Let \(D\subset E\) be a complex subspace and \(W:D\to E\)
a linear operator with closed graph. Take bounded complex linear maps
\(i:H\to L^2(X,E)\), \(p:L^2(X,E)\to H\) with \(pi=1\), and bounded
endomorphisms \(U,T\) of \(H\). Suppose the following hold.

* A norm-continuous operator-valued kernel \(A\) represents \(iUp\).
* For each \(v\in H\), almost everywhere \((iUv)(x)\in D\) and
  \(W((iUv)(x))=(iTv)(x)\).
* \(T\) is trace class.

Then there exists a bounded trace-class operator \(V\) on \(E\) with
\(\operatorname{tr}(V)=\operatorname{tr}(T)\) such that, for every bounded
endomorphism \(B\) of \(E\),
\[
 \operatorname{tr}(BV)=\operatorname{tr}(B_{L^2}\,iTp),
 \qquad (B_{L^2}z)(x)=B(z(x))\quad\text{almost everywhere}.
\]
For each \(v\in E\),
\[
 \int_X A(x,x)v\,d\mu(x)\in D,\qquad
 W\left(\int_X A(x,x)v\,d\mu(x)\right)=Vv.
\]
The first identity with arbitrary \(B\) expresses the partial trace over
the compact variable. The last formula identifies that partial trace
using the unweighted diagonal. The hypotheses allow a nondense domain
and do not impose trace class on \(U\).
