# Tate's homomorphism theorem at the characteristic

For abelian varieties \(A,B\) over a finite field \(k\) of characteristic \(p\), `PadicTateTheoremStatement` states the integral comparison

\[
\mathbb Z_p\otimes_{\mathbb Z}\operatorname{Hom}_k(A,B)
\ \simeq\
\operatorname{Hom}_{W(k),F,V}\bigl(D(B[p^\infty]),D(A[p^\infty])\bigr).
\]

The order of \(A\) and \(B\) on the right reflects contravariance. `PTorsionTower` identifies each finite level over \(k\) with the actual kernel \(A[p^n]\) and requires the compatible inclusion into \(A\). Its height is \(2\dim A\). In `PadicTateComparison`, the commuting squares with the inclusions into \(A\) and \(B\) specify the actual restriction of \(f\) to each finite level. Those restrictions determine the tower map because each torsion inclusion is a monomorphism. The equation for \(1\otimes f\) specifies the linear comparison on generators.

Waterhouse, *Abelian varieties over finite fields*, §1.2, pp. 524–525 (PDF pp. 5–6), constructs the \(p\)-divisible group from the torsion kernels and states this integral isomorphism as Tate's theorem on p. 525. In particular it gives injectivity. Kottwitz, *Points on some Shimura varieties over finite fields*, Lemma 10.8, pp. 406–407 (PDF pp. 34–35), uses the rational comparison for virtual abelian varieties, invoking Dieudonné theory for injectivity on p. 407. After inverting \(p\), \(V=pF^{-1}\), so the linear maps commuting with both operators are the linear maps commuting with Frobenius.

On the rational linear dual, the operator induced by Frobenius is \(\Phi(f)(x)=\sigma(f(F^{-1}x))\). The integral Dieudonné operators on the dual lattice \(\Lambda\) are \(p\Phi\) and \(\Phi^{-1}\), by the formulas in `DieudonneModule.dual`. Their integrality gives \(\Lambda\subseteq\Phi(\Lambda)\subseteq p^{-1}\Lambda\), the convention for the dual lattice in Kottwitz, §10, p. 403, and §16, p. 431 (PDF pp. 31 and 59).
