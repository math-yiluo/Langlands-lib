# Haar modulus of an automorphism that is linear in exponential coordinates

Let \(A\) be a finite-dimensional complete normed real algebra, \(G\le A^\times\)
a subgroup and \(V\subseteq A\) a real subspace with `IsExpLieAlgebra G V`:
\(\exp\) maps \(V\) into \(G\), and near \(0\) the elements of \(A\) whose
exponential lies in \(G\) belong to \(V\). With this hypothesis \(G\) is
locally compact, and the statements below give \(G\) its Borel σ-algebra.
For a continuous multiplicative equivalence \(e:G\to G\), Mathlib's
`mulEquivHaarChar e` is the positive real number \(c\) with
\(e^{*}\mu=c\,\mu\) for a Haar measure \(\mu\), that is
\(\mu(e(S))=c\,\mu(S)\).

## Results

- `IsExpLieAlgebra.mulEquivHaarChar_eq_absDet`: if \(T:V\to V\) is a linear
  equivalence with \(e(\exp X)=\exp(TX)\) for all \(X\in V\), then
  \(\texttt{mulEquivHaarChar}\,e=|\det T|\).
- `IsExpLieAlgebra.normalizerAdjoint a ha`: for \(a\in A^\times\) in the
  normalizer of \(G\), conjugation \(Y\mapsto aYa^{-1}\) maps \(V\) onto
  \(V\); this is that restriction as a linear equivalence of \(V\)
  (`normalizerAdjoint_val` gives its value).
- `IsExpLieAlgebra.mulEquivHaarChar_normalizerConj`: the Haar modulus of
  conjugation \(g\mapsto aga^{-1}\) of \(G\) (the Library's
  `HaarModulus.normalizerConj`) is \(|\det(\mathrm{Ad}(a)|_V)|\).

The last statement is the familiar formula
\(d(aga^{-1})=|\det\mathrm{Ad}(a)|_{\mathfrak g}|\,dg\) for a closed linear group
normalized by \(a\). The module
`Langlands.Geometry.Manifold.LinearLieGroup.AdjointModularCharacter` proves the
case \(a\in G\), where the Haar modulus is the modular character
(`IsExpLieAlgebra.modularCharacter_eq_absDetAdjoint`).

## Proof

For a basis \(b\) of \(V\) and \(\varepsilon>0\), let the exponential box
\(E_b(\varepsilon)\) be the image under \(\exp\) of the open
\(\varepsilon\)-ball in the coordinates of \(b\) (`exponentialBox`). The
Library's `IsExpLieAlgebra.exists_expHaarVolumeLimit` gives a constant
\(c>0\) such that, for every basis \(B\),
\[
  \frac{\mu(E_B(\varepsilon))}{(2\varepsilon)^d}\longrightarrow
  c\,|\det(\text{change of basis from }B\text{ to }b)|
  \qquad(\varepsilon\to0^+).
\]
Since \(e(\exp X)=\exp(TX)\), \(e\) maps \(E_b(\varepsilon)\) onto
\(E_{Tb}(\varepsilon)\). So \(\mu(E_{Tb}(\varepsilon))=a\,\mu(E_b(\varepsilon))\)
with \(a=\texttt{mulEquivHaarChar}\,e\). Taking the limits for \(b\) and
\(Tb\), whose change-of-basis determinant is \(\det T\), gives
\(a\,c=c\,|\det T|\). Cancel \(c\).

For the normalizer statement, \(\exp\) commutes with conjugation by a unit
(Mathlib's `NormedSpace.exp_units_conj`). Conjugation therefore maps the
one-parameter groups \(t\mapsto\exp(tX)\), \(X\in V\), into \(G\), and so
preserves \(V\), which is the set of such \(X\) by `IsExpLieAlgebra`. The
first result then applies with \(T=\mathrm{Ad}(a)|_V\).
