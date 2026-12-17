# Lang equations for the completed unramified integral subgroup

Let \(F\) be a nonarchimedean local field with residue field \(k\), \(E\) the inertia fixed field in its separable closure and \(L=\widehat E\). For a lift of geometric Frobenius under the absolute residue map, let \(\tau\) denote the automorphism of \(L\) obtained by completing its restriction to \(E\).

`CompletedLangStatement` asserts that \(\tau\) is inverse to `completedFieldArithmeticFrobenius`. Let \(G/F\) be a group scheme with an integral model \(M\) over \(\mathcal O_F\) as in `IntegralModel`, smooth with connected special fibre. Put \(N\subset G(L)\) equal to the image of the integral sections of the model extended to \(\mathcal O_L\). For each \(n>0\) and \(a\in N\) the statement gives \(b\in N\) such that
\[
  a\,\tau^n(b)=b,
\]
where the action on points is `rationalConjugate`.

This is the Lang step for the integral subgroup in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4 and Proposition 8.2.5, printed pp. 143–144. The version for all positive powers supports passage to finite residue extensions in the calculation with periodic points. It uses the actual Galois action on the completion and requires no periodicity of the integral points themselves.
