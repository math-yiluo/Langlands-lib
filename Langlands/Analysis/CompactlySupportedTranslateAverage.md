# Averages of left translates of compactly supported tests

Let \(G\) be a Hausdorff topological group, \(j\colon X\to G\) a continuous map, and
\(\eta\) a Borel measure on \(X\) finite on compact sets. For continuous
compactly supported complex functions \(w\) on \(X\) and \(b\) on \(G\),
`compactlySupportedLeftTranslateAverage` defines
\[
B(g)=\int_X w(x)b(j(x)^{-1}g)\,d\eta(x).
\]
Restricting to the topological support of \(w\) gives a finite measure. The
continuity of the curried kernel in the uniform norm and the bounded weighted
integral give continuity of \(B\). Its topological support lies in
\(j(\operatorname{tsupp}w)\operatorname{tsupp}b\), a compact subset of \(G\).

For a strongly continuous action \(\pi\) on a complex Banach space and a
left-invariant Borel measure \(\mu\) finite on compact subsets of \(G\),
`integral_compactlySupportedLeftTranslateAverage_smul` proves
\[
\int_G B(g)\pi(g)v\,d\mu(g)
=\int_X w(x)\pi(j(x))\left(\int_G b(g)\pi(g)v\,d\mu(g)\right)\,d\eta(x).
\]
The integrand on the product is continuous and supported in the product of
\(\operatorname{tsupp}w\) with \(j(\operatorname{tsupp}w)\operatorname{tsupp}b\).
The proof uses the compact-support form of Fubini's theorem, followed by
left invariance of \(\mu\) and commutation of the Bochner integral with each
continuous linear operator \(\pi(j(x))\).

Bernstein and Krötz use the group convolution specialization \(X=G\),
\(j=\mathrm{id}\), and \(\eta=\mu\) for the powers of the smoothing test in
*Smooth Fréchet Globalizations of Harish-Chandra Modules*, §12.1.5, Lemma 12.6
(arXiv v3, p. 61). The compact left average with \(j(k)=k a_{t(\tau)}\) gives
the compactly supported measure convolution in (12.4) on p. 62.
