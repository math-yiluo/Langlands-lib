# Translation polynomials for covering intertwining integrals

Over a number field \(F\), let \(G\) be an affine, locally finite type group scheme. Take the geometric unipotent radicals \(U\) of \(P\) and \(V\) of \(Q\), with \(P\) and the image of \(V\) via \(Q\) given by closed immersions into \(G\). The schemes \(P,V,M'\) are affine and \(M'\) is locally of finite type. The rational point \(w\) and \(c:M'\to M\) give the specified Weyl conjugation of the Levi maps. A finite central topological covering has a rational splitting \(\sigma\) and continuous homomorphic lifts \(j_U,j_V\) of the adelic radicals agreeing with \(\sigma\) on their rational points. Fix a source Iwasawa compact \(K\) with \(P(\mathbb A_F)K=G(\mathbb A_F)\).

Let \(b\) lift the image of \(m\in M'(\mathbb A_F)\) and set \(a=\sigma(w)^{-1}b\sigma(w)\). Write \(T_s f(e)=f(se)\) for left translation. Suppose the continuous function \(\phi\) is fixed by \(j_U(U(\mathbb A_F))\) and satisfies \(D(T_a)\phi=0\) for \(D\in\mathbb C[X]\).

`CoverIntertwiningTranslationPolynomialStatement` says that at a parameter \(\lambda\) for which the intertwining integrand is integrable at every argument, the function \(I_\lambda(\phi)\) given by the covering intertwining integral satisfies

\[
 D\big((\kappa x^\lambda)^{-1}T_b\big) I_\lambda(\phi)=0.
\]

Here \(x=l(c(m))\in P(\mathbb A_F)\), and \(\kappa\ne 0\) is the Haar ratio from `coverIntertwiningLeviTranslation`. The ratio is independent of \(K,\phi,D,\lambda\).

The proof `coverIntertwiningTranslationPolynomial` uses the covering Levi translation formula and its integrability equivalence at each power of \(b\). In the resulting finite sum of shifted integrands, the height twist is the same at each summand, so the input translation polynomial makes the sum zero pointwise. The generic lemma `aeval_comp_leftTranslationEnd_eq_zero_of_integral` takes this finite sum through the integral. The corresponding covariance and translation polynomials occur in Bernstein–Lapid, §6.2, (6.4)–(6.5), and §6.6, (6.13)–(6.15), and enter the difference equation in §8.5.
